import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeSignClose
/-! # The three rounds of signing against the game between -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
attribute [-simp] List.ofFn_succ
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {τ : Bool} {B B' : Back c} {w : Where c}
  {i : Fin c.N} {r : Run c.p} {z : Holder c}

/-! ## Replies -/
section Replies
variable {P : Setting} {y : HolderKey P} {C A : Finset (Fin P.N)} {S : List (Fin P.N)} {sh sh' : Share P.N} {O : Oracles} {d : Bytes} {pad}
  (hj : y.me ∈ S) (hC : y.me ∉ C) (fl : sh.flat S = sh'.flat S) (hA : S.toFinset = A) (hp : pad = y.pad O (S.filter (· ∈ C)) d)
  {v : Fin P.N → Fin P.N → ℕ → Fq}
  (hv : ∀ a ∈ S, a ≠ y.me → a ∉ C → O.values (label "pad") [y.holder a, le 4 (min y.me a : Fin P.N), le 4 (max y.me a : Fin P.N), d] =
    v (min y.me a) (max y.me a))
include hj hC fl hA hp hv
theorem sign_reply_one (u : Pairs P.N (Fin 308 → Fq)) (hu : ∀ a ∈ S, a ≠ y.me → a ∉ C → u (min y.me a) (max y.me a) = fun p : Fin 308 => v (min y.me a) (max y.me a) p) :
    send1 sh (fun n => y.pad O S d n) = send1 sh' (padsOf (A \ C) u y.me) + fun n : Fin 308 => pad n := by
  subst hA hp
  have : (fun n : Fin 308 => y.pad O S d n) = padsOf (S.toFinset \ C) u y.me + fun n : Fin 308 => y.pad O (S.filter (· ∈ C)) d n :=
    funext fun p => sign_split hj hC u (Pi.evalAddMonoidHom _ p) p fun a h1 h2 h3 => by rw [hv a h1 h2 h3, hu a h1 h2 h3]; rfl
  rw [this]
  simp only [send1, add_assoc, (sign_flat fl).2.2.1]
theorem sign_reply_two (u : Pairs P.N (Vec 5 Fq × Vec 6 Fq)) (hu : ∀ a ∈ S, a ≠ y.me → a ∉ C → u (min y.me a) (max y.me a) =
      (fun p : Fin (5 * 256) => v (min y.me a) (max y.me a) p, fun p : Fin (6 * 256) => v (min y.me a) (max y.me a) (1280 + p))) (sk sk') (e : sk = sk') (M ch) :
    send2 S.toFinset y.me sh sk M ch (fun n => y.pad O S d n, fun n => y.pad O S d (1280 + n)) =
      send2 A y.me sh' sk' M ch (padsOf (A \ C) u y.me) + (fun n : Fin (5 * 256) => pad n, fun n : Fin (6 * 256) => pad (1280 + n)) := by
  subst hA hp e
  have : ((fun n => y.pad O S d n, fun n => y.pad O S d (1280 + n)) : Vec 5 Fq × Vec 6 Fq) = padsOf (S.toFinset \ C) u y.me +
      (fun n : Fin (5 * 256) => y.pad O (S.filter (· ∈ C)) d n, fun n : Fin (6 * 256) => y.pad O (S.filter (· ∈ C)) d (1280 + n)) :=
    Prod.ext (funext fun p => sign_split hj hC u ((Pi.evalAddMonoidHom _ p).comp (AddMonoidHom.fst _ _)) p fun a h1 h2 h3 => by
        rw [hv a h1 h2 h3, hu a h1 h2 h3]; rfl)
      (funext fun p => sign_split hj hC u ((Pi.evalAddMonoidHom _ p).comp (AddMonoidHom.snd _ _)) _ fun a h1 h2 h3 => by
        rw [hv a h1 h2 h3, hu a h1 h2 h3]; rfl)
  rw [this]
  simp only [send2, add_assoc, (sign_flat fl).1, (sign_flat fl).2.1]
theorem sign_reply_three (u : Pairs P.N (Third P.N)) (hu : ∀ a ∈ S, a ≠ y.me → a ∉ C →
      Third.flat S (u (min y.me a) (max y.me a)) = Third.flat S (.of S (v (min y.me a) (max y.me a)))) (sk sk') (e : sk = sk') (K g G ch t x) :
    Third.flat S (send3 S.toFinset y.me sh sk K g G ch t x (.of S (y.pad O S d))) =
      Third.flat S (send3 A y.me sh' sk' K g G ch t x (padsOf (A \ C) u y.me) + .of S pad) := by
  subst hA hp e
  rw [sign_send3 fl]
  have parts (a h1 h2 h3) := List.append_inj (hu a h1 h2 h3) (by rw [List.length_ofFn, List.length_ofFn])
  suffices ∀ x : Third P.N, Third.flat S (x + .of S (y.pad O S d)) =
      Third.flat S (x + padsOf (S.toFinset \ C) u y.me + .of S (y.pad O (S.filter (· ∈ C)) d)) by
    simpa only [send3, add_zero] using this (send3 S.toFinset y.me sh' sk K g G ch t x 0)
  intro x
  refine congrArg₂ (· ++ ·) (congrArg ofFn (funext fun p => ?_)) ?_
  · simp only [Third.of, Prod.fst_add, Pi.add_apply, add_assoc]
    refine congrArg (x.1 p + ·) ?_
    exact sign_split hj hC u ((Pi.evalAddMonoidHom _ p).comp (AddMonoidHom.fst _ _)) p fun a h1 h2 h3 => by
      rw [hv a h1 h2 h3]; exact (congrFun (List.ofFn_injective (parts a h1 h2 h3).1) p).symm
  · refine List.flatMap_congr fun a ha => ?_
    refine congrArg (fun z => ofFn (coords z)) ?_
    simp only [Third.of, Prod.snd_add, Pi.add_apply, add_assoc, elemsAt, if_pos ha]
    refine congrArg (x.2 a + ·) ?_
    rw [← elem_coords ((padsOf (S.toFinset \ C) u y.me).2 a), ← elem_add]
    refine congrArg elem (funext fun b => ?_)
    let ev : Third P.N →+ Fq := ⟨⟨fun x => coords (x.2 a) b, by simpa using congrFun (coords_smul 0 0) b⟩, fun x z => by
      simp only [Prod.snd_add, Pi.add_apply, coords_add]⟩
    exact sign_split hj hC u ev _ fun a' h1 h2 h3 => by
      rw [hv a' h1 h2 h3]
      show _ = coords ((u _ _).2 a) b
      rw [sign_flatF (parts a' h1 h2 h3).2 a ha]
      simp only [Third.of, elemsAt, if_pos ha, coords_elem, add_assoc]
end Replies

section Keys
variable (S : D.Sound) {pk share} {sp : Signer (c.setting r pk)} (ky : Play.Keyed D.key ω i r share sp) (hi : i ∉ c.Cs)
include S ky hi
/-- The stream of a pair of honest signers, from either end. -/
theorem sign_pair (d : Bytes) (a : Fin c.N) (ha : a ∉ c.Cs) : D.O.values (label "pad")
    [sp.key.holder a, le 4 (min sp.key.me a : Fin c.N), le 4 (max sp.key.me a : Fin c.N), d] = padOf D r (min sp.key.me a) (max sp.key.me a) d := by
  rw [ky.2.2.2.1, ky.1]
  rcases le_total i a with h | h
  · simp only [padOf, padInp, min_eq_left h, max_eq_right h]
  · simp only [padOf, padInp, min_eq_right h, max_eq_left h, min_eq_left h, max_eq_right h, S.symm r (.inr i) (.inr a) hi ha]
omit hi in
/-- The pad toward corrupt signers that the reduction reads. -/
theorem sign_out (L : List (Fin c.N)) (d : Bytes) {f : Fin c.N → Bool} (hf : ∀ a, f a = true ↔ a ∈ c.Cs) : padOut (oraclesOf (D.fetched r ((L.filter (· ∈ c.Cs)).map fun a =>
    (.val (padInp (ofFn (D.zero r (.inr i) (.inr a))) i a d), false)))) D.zero i r L d = sp.key.pad D.O (L.filter f) d := by
  funext p
  simp only [padOut, HolderKey.pad, ky.1, ky.2.2.2.1]
  refine sum_congr (congrArg (List.toFinset · |>.erase i) (List.filter_congr fun a _ => Bool.eq_iff_iff.2
    ((@decide_eq_true_iff _ (_)).trans (hf a).symm))) fun a ha => congrArg _ ?_
  have m₀ := List.mem_filter.1 (List.mem_toFinset.1 (mem_of_mem_erase ha))
  have m : a ∈ L.filter (· ∈ c.Cs) := List.mem_filter.2 ⟨m₀.1, @decide_eq_true _ (_) ((hf a).1 m₀.2)⟩
  rw [S.bad r (.inr i) (.inr a) (.inr ((hf a).1 m₀.2))]
  have := fetched_hit (D := D) (r := r) (own := false) (l := (L.filter (· ∈ c.Cs)).map fun a =>
      (.val (padInp (ofFn (D.zero r (.inr i) (.inr a))) i a d), false)) (List.mem_map.2 ⟨a, m, rfl⟩)
    fun o ho => by obtain ⟨_, -, e⟩ := List.mem_map.1 ho; exact (congrArg Prod.snd e).symm
  show flat (D.fetched r _ (.val (padInp _ i a d))) p = flat (D.g (.val (padInp _ i a d))) p
  rw [this]; rfl
end Keys

/-! ## The parts of a step -/
theorem sign_forward {n S msg l mv held out goes v} (h : Go D.u τ (serveT (serve ω w) (forward D.zero i r z k n S msg l mv held out goes) B) t ((v, k'), B') t') :
    ∃ u t₁, Go D.u τ (back ω w mv B) t (u, B') t₁ ∧ k' = { k.put i r { z with held := held } with seen := k'.seen } ∧
      v = if goes u then out u (padOut (oraclesOf (D.fetched r ((S.filter (· ∈ c.Cs)).map fun a =>
        (.val (padInp (ofFn (D.zero r (.inr i) (.inr a))) i a (signLink D.O n msg l)), false)))) D.zero i r S (signLink D.O n msg l))
      else .error .Failed := by
  obtain ⟨u, B₁, t₁, g1, g⟩ := serves_bind.1 h
  split_ifs at g with e
  · obtain ⟨⟨d, k₁⟩, B₂, t₂, g2, g4⟩ := serves_bind.1 g
    obtain ⟨rfl, rfl, e1⟩ := sign_linked g2
    obtain ⟨F, B₃, t₃, g3, g5⟩ := serves_bind.1 g4
    obtain ⟨rfl, rfl, -⟩ := go_fetch g3
    obtain ⟨e2, rfl, -⟩ := serves_pure.1 g5
    cases e2
    exact ⟨u, t₁, go_play.1 g1, by rw [e1]; rfl, by rw [if_pos e]⟩
  · obtain ⟨e2, rfl, -⟩ := serves_pure.1 g
    cases e2
    exact ⟨u, t₁, go_play.1 g1, rfl, by rw [if_neg e]⟩
/-- Entries outside `X` stay, where the streams of the attempt are in the table. -/
theorem sign_stay {T T' : Tab c} {a X} (le : T.Le T') (cached : ∀ b ∈ a.1.req.senders, b ∉ c.Ch → (T (.stream a.1 a.2.1 b i)).isSome) {P : (x : Oracle c.p lock) → Raw x → Prop}
    (fill : ∀ x y, T' x = some y → T x = some y ∨ (T x = none ∧ signAsks a i X x ∧ P x y)) :
    (∀ x, ¬ X x → T' x = T x) ∧ ∀ x y, T' x = some y → T x = some y ∨ (X x ∧ P x y) := by
  have two (x y) (e : T' x = some y) : T x = some y ∨ (X x ∧ P x y) := (fill x y e).imp_right fun ⟨no, o, p⟩ => by
    rcases o with o | ⟨b, h1, h2, rfl⟩
    · exact ⟨o, p⟩
    · have := cached b h1 h2; rw [no] at this; cases this
  refine ⟨fun x nx => ?_, two⟩
  rcases e : T x with _ | y
  · rcases e' : T' x with _ | y
    · rfl
    · rcases two x y e' with h | h
      · rw [e] at h; cases h
      · exact absurd h.1 nx
  · exact le _ _ e
theorem sign_named {s : Rec c} {T : Tab c} {h a d nm} (H : HeldOk D k s i r h a d) (e : s.took a i = some nm) :
    shareAt T a i nm = shareAt T a i (namedAt D.O D.zero i r h.2.1 h.1.1) := by
  obtain ⟨nm', e', f⟩ := H.took
  obtain rfl := Option.some.inj (e.symm.trans e')
  unfold shareAt
  congr 1; funext b
  split_ifs with h1 h2
  exacts [f b h1 h2, rfl, rfl]
/-- What a step has to give, where `F` is the answer of the code's game. -/
def SignEnd (D : Lot c) (ω : Table c.p lock) (τ : Bool) (k : Notes c) (B : Back c) (k' : Notes c) (t' : Trace c) (B' : Back c) {ρ : Type} (v : ρ)
    (F : State c → ρ × State c) : Prop :=
  Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ∀ st, Coded D ω k st B → (F st).1 = v ∧ Coded D ω k' (F st).2 B')
/-- A request to a signer: a refusal with no call, or the signer's step. -/
theorem sign_enter {v : Except Abort Bytes} {fits : Prop} {f} (M : Mirror D ω k t B) (M' : k' = k → B' = B → Mirror D ω k' t' B') {t₁ t₂}
    (g : Go D.u τ (serveT (serve ω w) (toParty k (k.signers i r) fits (fun _ => True) f) B) t₁ ((v, k'), B') t₂)
    {F : State c → Except Abort Bytes × State c}
    (main : ∀ z, k.signers i r = some z → fits → Go D.u τ (serveT (serve ω w) (f z) B) t₁ ((v, k'), B') t₂ → SignEnd D ω τ k B k' t' B' v F) :
    SignEnd D ω τ k B k' t' B' v fun st => ofParty (st.code.signers i r) fits (fun _ => True) st (F st) := by
  unfold SignEnd
  dsimp only
  unfold toParty at g
  rcases hz : k.signers i r with _ | z <;> rw [hz] at g <;> dsimp only at g
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g
    cases e
    exact ⟨M' rfl rfl, fun _ _ st X => by rw [(X.parties _ (.refl _)).noSigner i r hz]; exact ⟨rfl, X⟩⟩
  have here (st) (X : Coded D ω k st B) : ∃ y, st.code.signers i r = some y := by
    obtain ⟨⟨share, pk⟩, hk⟩ := Option.isSome_iff_exists.1 ((M.good _ (.refl _)).signers.ok i r z hz).2.1
    exact ((X.parties _ (.refl _)).signers i r z hz share pk hk).imp fun _ h => h.1
  by_cases ft : fits
  · rw [if_neg (not_not.2 ft), if_pos trivial] at g
    obtain ⟨m1, m2⟩ := main z hz ft g
    refine ⟨m1, fun a b st X => ?_⟩
    obtain ⟨y, e⟩ := here st X
    simp only [ofParty, e, ft, not_true, if_false, if_true]
    exact m2 a b st X
  · rw [if_pos ft] at g
    obtain ⟨e, rfl, -⟩ := serves_pure.1 g
    cases e
    refine ⟨M' rfl rfl, fun _ _ st X => ?_⟩
    obtain ⟨y, e⟩ := here st X
    simp only [ofParty, e, ft, not_false_eq_true, if_true]
    exact ⟨trivial, X⟩
theorem sign_still (M : Mirror D ω k t B) (hz : k.signers i r = some z) : SignMoved D i r z z (fun _ => False) k k B B := by
  have put : k.put i r z = k := by simp only [Notes.put, Book.put, ← hz, update_eq_self]
  obtain ⟨-, -, -, h1, h2⟩ := (M.good _ (.refl _)).signers.ok i r z hz
  exact ⟨hz, by rw [put], ⟨rfl, rfl⟩, rfl, .refl _, fun _ _ _ _ => rfl, fun _ => rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩,
    fun _ h => h.elim, ⟨rfl, rfl, rfl⟩, .refl _, h1, h2⟩
/-- A refusal that changes nothing. -/
theorem sign_refuses {a reply step e} (hc : Calls D.key ω i r a reply @step) (M : Mirror D ω k t B) (hz : k.signers i r = some z) {st : State c}
    (X : Coded D ω k st B) {v₀} {nt : a.Reply → Code c → State c → State c} (note : ∀ x s, nt (reply (.error e)) x s = s)
    (main : ∀ pk (sp : Signer (c.setting r pk)), List.Forall₂ (SignSame D k B.s B.T i r) sp.held z.held → step D.O sp = (.error e, sp)) :
    (perform D.key D.g ω a .plain v₀ st nt).1 = reply (.error e) ∧ Coded D ω k (perform D.key D.g ω a .plain v₀ st nt).2 B :=
  (sign_still M hz).coded hc M (.refl k) X X.pads (fun x => ⟨st.answered, note _ _, X.logs.frame (.refl k) rfl rfl (fun _ h => h) fun _ h => h⟩)
    fun _ pk sp _ _ f => by rw [main pk sp f]; exact ⟨rfl, sp.held, rfl, f⟩
theorem sign_refused {a reply step e v t₁ t₂} (hc : Calls D.key ω i r a reply @step) (M : Mirror D ω k t B) (hz : k.signers i r = some z)
    (still : k' = k → B' = B → Mirror D ω k' t' B') {v₀} {nt : a.Reply → Code c → State c → State c} (note : ∀ x s, nt (reply (.error e)) x s = s)
    (g : Go D.u τ (serveT (serve ω w) (pure (.error e, k)) B) t₁ ((v, k'), B') t₂)
    (main : ∀ pk (sp : Signer (c.setting r pk)), List.Forall₂ (SignSame D k B.s B.T i r) sp.held z.held → step D.O sp = (.error e, sp)) :
    SignEnd D ω τ k B k' t' B' (reply v) fun st => perform D.key D.g ω a .plain v₀ st nt := by
  obtain ⟨e, rfl, -⟩ := serves_pure.1 g
  cases e
  exact ⟨still rfl rfl, fun _ _ st X => sign_refuses hc M hz X note main⟩
theorem sign_still' {q v} (M : Mirror D ω k t B) (go : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) (e1 : k' = k) (e2 : B' = B) :
    Mirror D ω k' t' B' := by
  subst e1 e2
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := sign_num_step M go nb
  exact ⟨n1, n2, n3, n4, n5, M.cells, fun C lc => let G := M.good C lc
    ⟨G.reach, G.procs, G.labels.frame (fun _ _ => .rfl) rfl rfl (.refl _) (.refl _) (fun _ _ _ _ => rfl) (steady_grows.step _ _ _ _ _ _ _ go), G.signers⟩⟩
theorem sign_held' (M : Mirror D ω k t B) (hz : k.signers i r = some z) {n h} (e : z.held[z.place n]? = some h) :
    ∃ a d, k.attempt i r n = some a ∧ HeldOk D k B.s i r h a d := by
  obtain ⟨a, d, H⟩ := ((M.good _ (.refl _)).signers.ok i r z hz).2.2.2.1 h (List.mem_of_getElem? e)
  exact ⟨a, d, place_named e ▸ H.named.1, H⟩
theorem HeldOk.signers {s : Rec c} {h a d} (H : HeldOk D k s i r h a d) : h.2.1.toFinset = a.1.req.signers ∧ h.2.1.length ≤ 1024 := by
  obtain ⟨y, -, f, e, -⟩ := H.named.2.2
  exact ⟨e ▸ f.signers.1, by have := f.signers.2.2.1; have := c.valid.1; omega⟩
theorem sign_lt {a b : Fin c.N} (ne : b ≠ a) : min a b < max a b := min_lt_max.2 ne.symm
theorem sign_in {s : Rec c} {h a d} (H : HeldOk D k s i r h a d) (hi : i ∉ c.Cs) {b} (hb : b ∈ h.2.1) (hc : b ∉ c.Cs) :
    min i b ∈ a.1.req.signers \ c.Cs ∧ max i b ∈ a.1.req.signers \ c.Cs := by
  have m (x) (h1 : x ∈ h.2.1) (h2 : x ∉ c.Cs) : x ∈ a.1.req.signers \ c.Cs := mem_sdiff.2 ⟨H.signers.1 ▸ List.mem_toFinset.2 h1, h2⟩
  rcases le_total i b with e | e
  · rw [min_eq_left e, max_eq_right e]; exact ⟨m _ H.mine hi, m _ hb hc⟩
  · rw [min_eq_right e, max_eq_left e]; exact ⟨m _ hb hc, m _ H.mine hi⟩
end Refine.GyreHelpedBatch.Play.Hashed
