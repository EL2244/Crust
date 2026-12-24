import Refine.GyreHelpedBatch.Statement.Relay
/-! # The relay of key generation hands on what parties send

Three claims on the specifications fit together. `PartiesSend` says that each reply of a party outside the batches, but the empty last one, has one of
the forms below, and names its parts.
`DeliversKeys` says that, on replies of one form and equal lengths, the coordinator gives each receiver the parts meant for it. `PartiesRead` says
what a party's step takes from such a message. `DealtAsSent` joins the three for the dealings. No claim joins them for the other rounds, or
says that an honest key generation ends.

The specifications have no cap on lengths. `Relays` ties the coordinator to the crate for replies under `2^40` bytes, and `Generates` ties a
party for messages under `2^32` bytes. A holder's last message stays under this cap. The forms that the relay of a batch admits can pass it,
and no claim bounds the honest messages of the two batches. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (B : ℕ → Bytes) (c : Committee)
/-- The relay answers, and party `q` gets a message with the property `P`. -/
def Gets (q : ℕ) (P : Bytes → Prop) : Prop := ∃ l b, relayKeys B c = some l ∧ l.length = c.parties ∧ l[q]? = some (some b) ∧ P b
/-- The parties below `n` other than `p`, in order. -/
def others (n p : ℕ) : List ℕ := (List.range n).filter (· ≠ p)
/-- Each helper `a` sends the reply `r a`, and the holders are silent. -/
def HelpersSend (r : Fin c.M → Bytes) : Prop := (∀ a : Fin c.M, B a = r a) ∧ ∀ p, c.M ≤ p → p < c.parties → B p = []
/-- The message holds the tag `t a j` of each helper `a`. -/
def HoldsTags (t : Fin c.M → ℕ → Bytes) (j : ℕ) (b : Bytes) : Prop := b.length = 32 * c.M ∧ ∀ a : Fin c.M, (b.drop (32 * a)).take 32 = t a j
/-- The message holds the fresh key `e p` and the ciphertext `x p` of each peer `p`. -/
def HoldsFirst (y : Linking) (e x : ℕ → Bytes) (b : Bytes) : Prop :=
  b.length = (y.n - 1) * 3136 ∧ ∀ p ∈ y.peers, y.part b 3136 0 1568 p = e p ∧ y.part b 3136 1568 1568 p = x p
/-- The message holds the ciphertext `x p` and the MAC `t p` of each peer `p`. -/
def HoldsSecond (y : Linking) (x t : ℕ → Bytes) (b : Bytes) : Prop :=
  b.length = (y.n - 1) * 1600 ∧ ∀ p ∈ y.peers, y.part b 1600 0 1568 p = x p ∧ y.part b 1600 1568 32 p = t p
/-- The lists that helper `j` reads from the message of the dealings, one from each party. -/
def readDealings (O : Oracles) (w : Member) (y : Party w.c) (j : Fin w.c.M) (b : Bytes) : Option (Fin w.c.parties → List Fq) :=
  (read (fun x : {x : Fin w.c.parties → List Fq // ∀ p : Fin w.c.parties, (x p).length = (y.sent O w p 0 j).length} =>
    (ofFn fun p => wire (x.1 p)).flatten) b).map (·.1)

/-! ## The coordinator -/

/-- The links: each party finds each peer's fresh key and ciphertext, and then its ciphertext and MAC. -/
def DeliversLinks : Prop := ∀ (y : Linking) (x t : ℕ → ℕ → Bytes), y.n = c.parties → y.me < y.n → (∀ p q, (x p q).length = 1568) →
  (∀ e : ℕ → Bytes, (∀ p < y.n, (e p).length = 1568 ∧ B p = 16 :: e p ++ (others y.n p).flatMap (x p)) →
    Gets B c y.me (HoldsFirst y e (x · y.me))) ∧
  ((∀ p q, (t p q).length = 32) → (∀ p < y.n, B p = 17 :: (others y.n p).flatMap fun q => x p q ++ t p q) →
    Gets B c y.me (HoldsSecond y (x · y.me) (t · y.me)))
/-- The rounds of helpers: the messages of a batch, open lists, lists under MACs, and the MACs on `kid` and the image in setting A. -/
def DeliversLists : Prop := ∀ (j : Fin c.M) (n : ℕ) (v : Fin c.M → List Fq) (t : Fin c.M → ℕ → Bytes), (∀ a, (v a).length = n) →
  (∀ a b, (t a b).length = 32) →
  (∀ l, relayBatch B c.geo = some l → (∀ p, c.M ≤ p → p < c.parties → B p = []) → Gets B c j (l[j]? = some ·)) ∧
  (n ≤ 32 → HelpersSend B c (fun a => 19 :: wire (v a)) → Gets B c j (readLists c.M n · = some v)) ∧
  (n ∈ [0, 32, 1536] → HelpersSend B c (fun a => 20 :: wire (v a) ++ (List.range c.M).flatMap (t a)) →
    Gets B c j (readDelivery (fun _ => n) · = some (v, (t · j)))) ∧
  (c.shared → HelpersSend B c (fun a => 21 :: (List.range c.M).flatMap (t a)) → Gets B c j (HoldsTags c t j))
/-- The last replies in setting B: helpers get the MACs on `kid` and the image, and a holder
gets the key and digest of helper 0 with the part of each helper. -/
def DeliversLast : Prop := ∀ (t : Fin c.M → ℕ → Bytes) (rho : Fin c.M → Rho) (τ : Fin c.M → Vec 6 Fq) (d : Fin c.M → Dig)
    (v : Fin c.M → List Fq) (m : Fin c.M → Fin c.N → List Fq) (s : Fin c.M → Fin c.N → Fin 32 → Fin 256),
  c.shared = false → (∀ a b, (t a b).length = 32) → (∀ a, (v a).length = c.handed) →
  (∀ a i, (m a i).length = if i ∈ Deal.maskSeeds c.N c.T a then 0 else c.handed) →
  HelpersSend B c (fun a => 21 :: (List.range c.M).flatMap (t a) ++ (ofFn (rho a) ++ wire (ofFn (τ a)) ++ ofFn (d a) ++ wire (v a) ++
    (List.finRange c.N).flatMap fun i => wire (m a i) ++ ofFn (s a i))) →
  (∀ j : Fin c.M, Gets B c j (HoldsTags c t j)) ∧ ∀ (i : Fin c.N) (z : Fin c.M), z.val = 0 → Gets B c (c.M + i) fun b =>
    ∃ x ∈ read (Party.Handed.bytes (i := i)) b, x.rho = rho z ∧ x.t = τ z ∧ x.dg = d z ∧ x.v = v ∧ x.m = (m · i) ∧ x.tag = (s · i)
/-- The dealings: a helper reads the list that each party sent it. A party's own dealing has the lengths that the relay tests. -/
def DeliversForms (O : Oracles) (w : Member) (y : Party w.c) : Prop :=
  (∀ b, (((w.c.helper b).map (y.sent O w w.me (w.values O))).getD []).length = w.c.due w.me b) ∧
  ∀ (v : ℕ → ℕ → List Fq) (j : Fin w.c.M), (∀ p < w.c.parties, (∀ b, (v p b).length = w.c.due p b) ∧
      B p = 18 :: le 4 w.c.parties ++ (List.range w.c.parties).flatMap (wire <| v p ·)) →
    Gets B w.c j (readDealings O w y j · = some fun p : Fin w.c.parties => v p j)
/-- A holder that is no helper gets no message after the dealings, until the last replies. An empty message would end it. -/
def Skips : Prop := ∀ l t p, relayKeys B c = some l → (B 0).head?.map (·.val) = some t → t ∈ [1, 2, 3, 4, 18, 19, 20] →
  c.M ≤ p → p < c.parties → l[p]? = some none
/-- **The relay of key generation hands on the parts of each form.** -/
def DeliversKeys : Prop := ∀ O (w : Member) (y : Party w.c) (B : ℕ → Bytes),
  DeliversLinks B w.c ∧ DeliversForms B O w y ∧ DeliversLists B w.c ∧ DeliversLast B w.c ∧ Skips B w.c

/-! ## The parties -/

/-- The strings `t a` have 32 bytes, and are the party's MACs to the other helpers. -/
def Party.Tags (O : Oracles) (w : Member) (y : Party w.c) (t : ℕ → Bytes) (stage : ℕ) (d body : Bytes) : Prop :=
  (∀ a, (t a).length = 32) ∧ ∀ a ≠ w.me, t a = y.mac O w w.me a stage d body
/-- **Parties send these forms.** At each state that messages reach, a reply of the links, the dealing, a reply between the batches and the
reply after batch 2 have the forms that `DeliversKeys` takes, and each part is the value that the new state `z` names for its receiver. -/
def PartiesSend : Prop := ∀ O K raw (w : Member) l b r, let c := w.c; let y := w.after O K raw l; let z := (y.round O K w b).2
  (y.round O K w b).1 = .ok r → (y.link.n = c.parties ∧ y.link.me = w.me) ∧
  (y.phase = .start → ∃ x : ℕ → Bytes, (∀ q, (x q).length = 1568) ∧ z.link.freshKey w.me = K.key y.link.fresh ∧
    (∀ q ∈ y.link.peers, y.link.enclose O K 0 (y.link.keys q) q = some (x q, z.link.sent q)) ∧
    r = 16 :: K.key y.link.fresh ++ (others c.parties w.me).flatMap x) ∧
  (y.phase = .keys → ∃ x t : ℕ → Bytes, (∀ q, (x q).length = 1568 ∧ (t q).length = 32) ∧
    (∀ q ∈ y.link.peers, y.link.enclose O K 1 (z.link.freshKey q) q = some (x q, z.link.freshSent q) ∧
      t q = z.link.mac O (z.link.lasting q) w.me q (z.link.freshKey w.me) (z.link.freshKey q) (x q)) ∧
    r = 17 :: (others c.parties w.me).flatMap fun q => x q ++ t q) ∧
  (y.phase = .ciphers → r = z.deal O w ∧ ∃ v : ℕ → List Fq, (∀ q, (v q).length = c.due w.me q) ∧
    (∀ j : Fin c.M, v j = z.sent O w w.me (w.values O) j) ∧ r = 18 :: le 4 c.parties ++ (List.range c.parties).flatMap (wire <| v ·)) ∧
  (z.phase = .middle → ∃ j : Fin c.M, j.val = w.me ∧
    ((∃ u k, z.node O w j = .list u k ∧ u.length ≤ 32 ∧ r = 19 :: wire (u.map (·.1))) ∨
    ∃ v s t, ((∃ k, z.node O w j = .echo k ∧ v = [] ∧ s = 4) ∨ ∃ u k, z.node O w j = .sealed u k ∧ v = u.map (·.1) ∧ s = z.seals w) ∧
      v.length ∈ [0, 32, 1536] ∧ z.Tags O w t s z.dg (three v) ∧ r = 20 :: wire v ++ (List.range c.M).flatMap t)) ∧
  (y.phase = .products → z.phase = .final → ∃ t, z.Tags O w t 2 (ofFn z.kid) (keyImage z.rho z.t) ∧
    if c.shared then r = 21 :: (List.range c.M).flatMap t else
    let S := Deal.maskSeeds c.N c.T w.me; let st (i : Fin c.N) := z.stream O w w.me (c.M + i)
    ∃ (d : Dig) (v : List Fq) (m : Fin c.N → List Fq) (s : Fin c.N → Fin 32 → Fin 256),
      (v.length = c.handed ∧ ∀ i, (m i).length = if i ∈ S then 0 else c.handed) ∧
      (ofFn d = z.dg ∧ v = (List.range c.handed).map (Deal.masked S st z.kept) ∧ ∀ i, m i = Deal.maskSent S st c.handed i ∧
        ofFn (s i) = z.mac O w w.me (c.M + i) 3 (ofFn z.kid) (z.handBody w v (m i))) ∧
      r = 21 :: (List.range c.M).flatMap t ++ (ofFn z.rho ++ wire (ofFn z.t) ++ ofFn d ++ wire v ++
        (List.finRange c.N).flatMap fun i => wire (m i) ++ ofFn (s i)))
/-- **Parties read these parts.** On a message that holds them, a round outside the batches passes if its tests on the parts pass, and takes
its new values from them. Between the batches this is said of `hear`, after which the plan may still refuse. It adds the lists to the view, and
sealed lists also set the digest and `rho` or `t`. A message that a holder reads
has under `2^31` bytes, and `Receives` says what the holder keeps. -/
def PartiesRead : Prop := ∀ O (K : Kem) (w : Member) (y : Party w.c) b, let k := y.link; let z := y.round O K w b
  (∀ e x, y.phase = .keys → HoldsFirst k e x b → (∀ p ∈ k.peers, (K.dec k.own (x p)).isSome ∧ (k.enclose O K 1 (e p) p).isSome) →
    z.1.isOk ∧ ∀ p ∈ k.peers,
      z.2.link.freshKey p = e p ∧ z.2.link.lasting p = k.ordered O "pair" p (k.sent p) ((K.dec k.own (x p)).getD [])) ∧
  (∀ x t, y.phase = .ciphers → HoldsSecond k x t b → (∀ p ∈ k.peers,
      t p = k.mac O (k.lasting p) p k.me (k.freshKey p) (k.freshKey k.me) (x p) ∧ (K.dec k.fresh (x p)).isSome) →
    z.1.isOk ∧ z.2.lasting = k.lasting ∧ ∀ p ∈ k.peers, z.2.runKey p = k.ordered O "run" p (k.freshSent p) ((K.dec k.fresh (x p)).getD [])) ∧
  (∀ j : Fin w.c.M, j.val = w.me →
    (∀ v, y.phase = .deals → readDealings O w y j b = some v → z.1.isOk ∧ ∀ p : Fin w.c.parties, z.2.got p = v p) ∧
    (∀ u n L, y.node O w j = .list u n → readLists w.c.M u.length b = some L → L j = u.map (·.1) → Party.Fit w u L →
      ∃ y', y.hear O w j b = .ok y' ∧ y'.view = y.view ++ [.listed (polysOf w.c.M u.length L)]) ∧
    (∀ n L τ, y.node O w j = .echo n → readDelivery (fun _ => 0) b = some (L, τ) → L j = [] →
      (∀ a ≠ j, τ a = y.mac O w a w.me 4 y.dg (three (L a))) → ∃ y', y.hear O w j b = .ok y' ∧ y'.view = y.view ++ [.echoed]) ∧
    (∀ u n L τ, y.node O w j = .sealed u n → readDelivery (fun _ => u.length) b = some (L, τ) → L j = u.map (·.1) →
      (∀ a ≠ j, τ a = y.mac O w a w.me (y.seals w) y.dg (three (L a))) → Party.Fit w u L →
      let V := polysOf w.c.M u.length L
      ∃ y', y.hear O w j b = .ok y' ∧ y'.view = y.view ++ [.sealed V] ∧
        y'.dg = ofFn (O.digest (label "keygen-common") [y.dg, (ofFn L).flatMap three]) ∧
        if y.seals w = 0 then y'.rho = Key.rhoOf (Key.atZero 32 V) else y'.t = Key.atZero (6 * 256) V) ∧
    ∀ t, y.phase = .final → HoldsTags w.c t j b → (∀ a ≠ j, t a j = y.mac O w a w.me 2 (ofFn y.kid) (keyImage y.rho y.t)) →
      z = (.ok [], { y with phase := .done })) ∧
  ∀ i : Fin w.c.N, ∀ x ∈ read (Party.Handed.bytes (c := w.c) (i := i)) b, b.length < 2 ^ 31 ∧
    (w.me = w.c.M + i → y.phase = .final → expand x.rho ≠ none → (∀ a : Fin w.c.M, ofFn (x.tag a) = y.mac O w a w.me 3
        (ofFn (w.kidOf O (ofFn x.dg) x.rho x.t)) (keyImage x.rho x.t ++ ofFn x.rho ++ three (ofFn x.t) ++ three (x.v a) ++ three (x.m a))) →
      z.1 = .ok [] ∧ z.2.phase = .done ∧ z.2.rho = x.rho ∧ z.2.t = x.t)
/-- **The dealings arrive as sent.** If each party `p` of one committee replies with its own dealing, then each helper that waits for the
dealings takes the coordinator's message, and holds of each party the list that this party sent it. -/
def DealtAsSent : Prop := ∀ O K (c : Committee) (v : c.Valid) (task own seed : ℕ → Bytes) (keys : ℕ → ℕ → Bytes) (y : Fin c.parties → Party c) B,
  let w (p : Fin c.parties) : Member := ⟨c, v, p, p.2, task p, keys p, own p, seed p⟩
  (∀ p : Fin c.parties, B p = Party.deal O (w p) (y p)) → ∀ (j : Fin c.M) (q : Fin c.parties), q.val = j → (y q).phase = .deals →
    Gets B c j fun b => let z := Party.round O K (w q) (y q) b
      z.1.isOk ∧ ∀ p : Fin c.parties, z.2.got p = Party.sent O (w p) (y p) p ((w p).values O) j
end Refine.GyreHelpedBatch
