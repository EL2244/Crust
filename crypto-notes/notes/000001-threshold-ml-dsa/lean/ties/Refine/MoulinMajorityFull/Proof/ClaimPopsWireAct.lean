import Refine.MoulinMajorityFull.Proof.ClaimPopsDefs
import Refine.MoulinMajorityFull.Proof.ClaimPopsSeq
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β ι : Type}

def SSVP : ℕ → Option ℕ → Prog (Vault G) Vault.Reply α → (α → ℕ → Option ℕ → Prop) → Prop
  | n, b, .ret a, P => P a n b
  | n, b, .draw d k, P => ∀ x ∈ d.support, SSVP n b (k x) P
  | n, _, .ask (.sec .source _) k, P => 1 ≤ n ∧ ∀ r, SSVP (n - 1) (some (2 ^ 25)) (k r) P
  | n, b, .ask (.sec .nonce _) k, P => ∃ c, b = some c ∧ 64 ≤ c ∧ ∀ r, SSVP n (some (c - 64)) (k r) P
  | n, b, .ask (.sec .seed _) k, P => ∃ c, b = some c ∧ 64 ≤ c ∧ ∀ r, SSVP n (some (c - 64)) (k r) P
  | n, b, .ask (.sec (.enc _) _) k, P => ∃ c, b = some c ∧ 32 ≤ c ∧ ∀ r, SSVP n (some (c - 32)) (k r) P
  | n, b, .ask (.sec (.ask f) _) k, P => isSource (.inr f) = false ∧ ∀ r, SSVP n b (k r) P
  | n, b, .ask (.step ..) k, P => 1 ≤ n ∧ ∀ r, SSVP (n - 1) (b.map (min · (2 ^ 25 - 64))) (k r) P
  | n, b, .ask _ k, P => ∀ r, SSVP n b (k r) P

theorem ssv_of_ssvp : ∀ (p : Prog (Vault G) Vault.Reply α) {n : ℕ} {b : Option ℕ} {P : α → ℕ → Option ℕ → Prop},
    SSVP n b p P → SSV n b p := by
  intro p
  induction p with
  | ret a => intro n b P _; trivial
  | draw d k ih => intro n b P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n b P h
    cases q with
    | sec x hx =>
      cases x <;> first
        | exact ⟨h.1, fun r => ih r (h.2 r)⟩
        | (obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩)
        | exact fun r => ih r (h r)
        | (simp [SecretCall.kept] at hx)
    | step l r p => exact ⟨h.1, fun y => ih y (h.2 y)⟩
    | _ => exact fun r => ih r (h r)

theorem ssvp_bind {f : α → Prog (Vault G) Vault.Reply β} :
    ∀ (p : Prog (Vault G) Vault.Reply α) {n : ℕ} {b : Option ℕ} {P : β → ℕ → Option ℕ → Prop},
      SSVP n b p (fun a n' b' => SSVP n' b' (f a) P) → SSVP n b (p.bind f) P := by
  intro p
  induction p with
  | ret a => intro n b P h; exact h
  | draw d k ih => intro n b P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n b P h
    cases q with
    | sec x hx =>
      cases x <;> first
        | exact ⟨h.1, fun r => ih r (h.2 r)⟩
        | (obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩)
        | exact fun r => ih r (h r)
    | step l r p => exact ⟨h.1, fun y => ih y (h.2 y)⟩
    | _ => exact fun r => ih r (h r)

theorem SSVP.imp : ∀ (p : Prog (Vault G) Vault.Reply α) {n : ℕ} {b : Option ℕ} {P P' : α → ℕ → Option ℕ → Prop},
      SSVP n b p P → (∀ a n' b', P a n' b' → P' a n' b') → SSVP n b p P' := by
  intro p
  induction p with
  | ret a => intro n b P P' h u; exact u _ _ _ h
  | draw d k ih => intro n b P P' h u; exact fun x hx => ih x (h x hx) u
  | ask q k ih =>
    intro n b P P' h u
    cases q with
    | sec x hx =>
      cases x <;> first
        | exact ⟨h.1, fun r => ih r (h.2 r) u⟩
        | (obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r) u⟩)
        | exact fun r => ih r (h r) u
    | step l r p => exact ⟨h.1, fun y => ih y (h.2 y) u⟩
    | _ => exact fun r => ih r (h r) u

def SW (n : ℕ) (b : Option ℕ) (p : W G α) (P : α → ℕ → Option ℕ → Prop) : Prop :=
  ∀ ws, SSVP n b (p ws) fun r n' b' => ∀ a, r.1 = some a → P a n' b'
def SecNeutral : SecretCall G → Prop | .source | .nonce | .seed | .enc _ | .ask _ | .wideMask => False | _ => True

section
variable {n : ℕ} {b : Option ℕ}
theorem sw_pure {P : β → ℕ → Option ℕ → Prop} {x : β} (h : P x n b) : SW n b (pure x : W G β) P := fun _ => fun a e => by cases e; exact h
theorem sw_fail {P : β → ℕ → Option ℕ → Prop} : SW n b (failure : W G β) P := fun _ => fun a e => by cases e
theorem sw_then {P : β → ℕ → Option ℕ → Prop} {p : W G α} {f : α → W G β} {Q : α → ℕ → Option ℕ → Prop} (h : SW n b p Q)
    (u : ∀ a n' b', Q a n' b' → SW n' b' (f a) P) : SW n b (p >>= f) P := by
  intro ws
  refine ssvp_bind _ (SSVP.imp _ (h ws) fun r n' b' hr => ?_)
  rcases r with ⟨_ | a, ws'⟩
  · exact fun a e => by cases e
  · exact u a n' b' (hr a rfl) ws'
theorem sw_get {P : β → ℕ → Option ℕ → Prop} {f : Wires G → W G β} (h : ∀ s, SW n b (f s) P) : SW n b (get >>= f) P := fun s => h s s
theorem sw_modify {P : β → ℕ → Option ℕ → Prop} {u : Wires G → Wires G} {f : Unit → W G β} (h : SW n b (f ()) P) : SW n b (modify u >>= f) P :=
  fun s => h (u s)
theorem sw_need {P : β → ℕ → Option ℕ → Prop} {p : Prop} {f : Unit → W G β} (h : SW n b (f ()) P) : SW n b (need' p >>= f) P := by
  unfold need'; split_ifs
  exacts [h, sw_fail]
theorem sw_plain {v : Vault G} {P : v.Reply → ℕ → Option ℕ → Prop} (hv : ∀ x hx, v ≠ .sec x hx) (hs : ∀ l r p, v ≠ .step l r p)
    (h : ∀ r, P r n b) : SW n b (MoulinMajority.down v) P := by
  intro ws
  cases v with
  | sec x hx => exact absurd rfl (hv x hx)
  | step l r p => exact absurd rfl (hs l r p)
  | _ => exact fun r a e => by cases e; exact h r
theorem sw_neutral {x : SecretCall G} {hx : x.kept = false} {P : (Vault.sec x hx).Reply → ℕ → Option ℕ → Prop} (hn : SecNeutral x)
    (h : ∀ r, P r n b) : SW n b (MoulinMajority.down (.sec x hx)) P := by
  intro ws
  cases x <;> first | exact hn.elim | exact fun r a e => by cases e; exact h r
theorem sw_source {hx : (SecretCall.source (G := G)).kept = false} {P : Unit → ℕ → Option ℕ → Prop} (hn : 1 ≤ n)
    (h : P () (n - 1) (some (2 ^ 25))) : SW n b (MoulinMajority.down (.sec .source hx)) P := fun _ => ⟨hn, fun _ a e => by cases e; exact h⟩
theorem sw_nonce {hx : (SecretCall.nonce (G := G)).kept = false} {P : Bytes → ℕ → Option ℕ → Prop} {c : ℕ} (hb : b = some c) (hc : 64 ≤ c)
    (h : ∀ r, P r n (some (c - 64))) : SW n b (MoulinMajority.down (.sec .nonce hx)) P :=
  fun _ => ⟨c, hb, hc, fun r a e => by cases e; exact h r⟩
theorem sw_seed {hx : (SecretCall.seed (G := G)).kept = false} {P : ℕ → ℕ → Option ℕ → Prop} {c : ℕ} (hb : b = some c) (hc : 64 ≤ c)
    (h : ∀ r, P r n (some (c - 64))) : SW n b (MoulinMajority.down (.sec .seed hx)) P :=
  fun _ => ⟨c, hb, hc, fun r a e => by cases e; exact h r⟩
theorem sw_enc {y : Party G ⊕ Bytes} {hx : (SecretCall.enc y).kept = false} {P : Option (Bytes × ℕ) → ℕ → Option ℕ → Prop} {c : ℕ}
    (hb : b = some c) (hc : 32 ≤ c) (h : ∀ r, P r n (some (c - 32))) : SW n b (MoulinMajority.down (.sec (.enc y) hx)) P :=
  fun _ => ⟨c, hb, hc, fun r a e => by cases e; exact h r⟩
theorem sw_ask {f : Fun} {hx : (SecretCall.ask (G := G) f).kept = false} {P : f.Ans → ℕ → Option ℕ → Prop} (hf : isSource (.inr f) = false)
    (h : ∀ r, P r n b) : SW n b (MoulinMajority.down (.sec (.ask f) hx)) P := fun _ => ⟨hf, fun r a e => by cases e; exact h r⟩
theorem sw_step {l : Link G} {r : Broadcast G} {p : Private G} {P : Response G → ℕ → Option ℕ → Prop} (hn : 1 ≤ n)
    (h : ∀ y, P y (n - 1) (b.map (min · (2 ^ 25 - 64)))) : SW n b (MoulinMajority.down (.step l r p)) P :=
  fun _ => ⟨hn, fun y a e => by cases e; exact h y⟩
end

def SWPlain (p : W G α) : Prop := ∀ (n : ℕ) (b : Option ℕ) {P : α → ℕ → Option ℕ → Prop}, (∀ r, P r n b) → SW n b p P

section
theorem swp_pure {x : α} : SWPlain (pure x : W G α) := fun _ _ _ h => sw_pure (h x)
theorem swp_fail : SWPlain (failure : W G α) := fun _ _ _ _ => sw_fail
theorem swp_then {p : W G α} {f : α → W G β} (h : SWPlain p) (u : ∀ x, SWPlain (f x)) : SWPlain (p >>= f) :=
  fun n b P hP => sw_then (Q := fun a n' b' => n' = n ∧ b' = b) (h n b fun _ => ⟨rfl, rfl⟩)
    fun a n' b' ⟨e1, e2⟩ => by rw [e1, e2]; exact u a n b hP
theorem swp_map {p : W G α} {f : α → β} (h : SWPlain p) : SWPlain (f <$> p) :=
  swp_then (f := fun x => pure (f x)) h fun _ => swp_pure
theorem swp_get {f : Wires G → W G β} (h : ∀ s, SWPlain (f s)) : SWPlain (get >>= f) := fun n b _ hP s => h s n b hP s
theorem swp_set {s' : Wires G} {f : Unit → W G β} (h : SWPlain (f ())) : SWPlain (set s' >>= f) := fun n b _ hP _ => h n b hP s'
theorem swp_modify {u : Wires G → Wires G} {f : Unit → W G β} (h : SWPlain (f ())) : SWPlain (modify u >>= f) :=
  fun n b _ hP s => h n b hP (u s)
theorem swp_need {p : Prop} {f : Unit → W G β} (h : SWPlain (f ())) : SWPlain (need' p >>= f) := by
  unfold need'; split_ifs
  exacts [h, swp_fail]
theorem swp_ite' {p q : W G α} {f : α → W G β} {c : Prop} [Decidable c] (hp : SWPlain p) (hq : SWPlain q) (u : ∀ x, SWPlain (f x)) :
    SWPlain (if c then p >>= f else q >>= f) := by
  split_ifs
  exacts [swp_then hp u, swp_then hq u]
theorem swp_plain {v : Vault G} (hv : ∀ x hx, v ≠ .sec x hx) (hs : ∀ l r p, v ≠ .step l r p) : SWPlain (MoulinMajority.down v) :=
  fun _ _ _ hP => sw_plain hv hs hP
theorem swp_neutral {x : SecretCall G} {hx : x.kept = false} (hn : SecNeutral x) : SWPlain (MoulinMajority.down (.sec x hx)) :=
  fun _ _ _ hP => sw_neutral hn hP
theorem swp_ask {f : Fun} {hx : (SecretCall.ask (G := G) f).kept = false} (hf : isSource (.inr f) = false) :
    SWPlain (MoulinMajority.down (.sec (.ask f) hx)) := fun _ _ _ hP => sw_ask hf hP
theorem swp_hash (w : String) (ps : List Bytes) : SWPlain (Hash w ps : W G Bytes) := swp_neutral trivial
theorem swp_mapM {f : ι → W G α} (L : List ι) (h : ∀ i, SWPlain (f i)) : SWPlain (L.mapM f) := by
  induction L with
  | nil => exact swp_pure
  | cons i L ih => rw [List.mapM_cons]; exact swp_then (h i) fun _ => swp_then ih fun _ => swp_pure
theorem swp_filterM {f : ι → W G Bool} (L : List ι) (h : ∀ i, SWPlain (f i)) : SWPlain (L.filterM f) := by
  suffices u : ∀ (L acc : List ι), SWPlain (List.filterAuxM f L acc) by
    unfold List.filterM; exact swp_then (u L []) fun _ => swp_pure
  intro L; induction L with
  | nil => exact fun _ => swp_pure
  | cons i L ih => exact fun acc => swp_then (h i) fun _ => ih _
end

section
variable {k : Kit G} {l : Link G}
theorem swp_entry (b : Message G) (f : MoulinMajority.Field G) : SWPlain (l.entry b f) := by
  unfold Link.entry
  split <;> try exact swp_pure
  split
  · exact swp_map (swp_mapM _ fun _ => swp_neutral trivial)
  · exact swp_map (swp_mapM _ fun _ => swp_neutral trivial)
  · exact swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e
theorem swp_message (b : Message G) : SWPlain (l.message b) := by
  refine swp_map (swp_mapM _ fun f => ?_)
  refine swp_then (swp_entry b f) fun x => ?_
  cases f <;> first | exact swp_pure | exact swp_map (swp_mapM _ fun _ => swp_neutral trivial)
theorem swp_put (c : ℕ) (y : Response G) : SWPlain (l.put c y) := by
  cases y <;> first | exact swp_modify (swp_message _) | exact swp_modify swp_pure
theorem swp_spoiled (x : Cut G) : SWPlain (l.spoiled x) := by
  refine swp_map (swp_filterM _ ?_)
  rintro ⟨⟨f, j⟩, y⟩
  cases f <;> first | exact swp_pure | exact swp_map (swp_neutral trivial)
theorem swp_keyed (x : Cut G) (s : Wires G) : SWPlain (l.keyed k x s) := by
  unfold Link.keyed
  refine swp_ite' swp_pure (swp_hash _ _) fun y => ?_
  refine swp_then (swp_mapM _ fun _ => ?_) fun got => swp_then (swp_mapM _ fun _ => swp_map (swp_neutral trivial)) fun _ => swp_pure
  exact swp_need (swp_map (swp_neutral trivial))
theorem swp_keyHash (key : KeyInfo) : SWPlain (keyHash (G := G) key) :=
  swp_then (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) fun _ => swp_then (swp_hash _ _) fun _ => swp_hash _ _
theorem sw_then_plain {n : ℕ} {b : Option ℕ} {P : β → ℕ → Option ℕ → Prop} {p : W G α} {f : α → W G β} (h : SWPlain p)
    (u : ∀ x, SW n b (f x) P) : SW n b (p >>= f) P :=
  sw_then (Q := fun _ n' b' => n' = n ∧ b' = b) (h n b fun _ => ⟨rfl, rfl⟩) fun a n' b' ⟨e1, e2⟩ => by rw [e1, e2]; exact u a
theorem sw_ite' {n : ℕ} {b : Option ℕ} {P : β → ℕ → Option ℕ → Prop} {p q : W G α} {f : α → W G β} {c : Prop} [Decidable c]
    (hp : SWPlain p) (hq : SWPlain q) (u : ∀ x, SW n b (f x) P) : SW n b (if c then p >>= f else q >>= f) P := by
  split_ifs
  exacts [sw_then_plain hp u, sw_then_plain hq u]
theorem isSource_audit (rid w : Bytes) : isSource (.inr (Fun.g (label "audit") (encode [rid, w]))) = false := by
  simp only [isSource, decide_eq_false_iff_not]
  decide +kernel
theorem sw_reply (b : Option ℕ) (c : ℕ) (common private' : Bytes) :
    SW 1 b (l.reply k c common private') fun _ _ _ => True := by
  unfold Link.reply
  refine sw_get fun s => sw_need (sw_modify ?_)
  rcases e : l.cut common private' with _ | x
  · exact sw_fail
  dsimp only
  suffices rest : SW 1 b _ (fun _ _ _ => True) by
    rcases x.listed l.party with _ | y
    · exact rest
    · exact sw_then_plain (swp_entry _ _) fun _ => sw_need rest
  refine sw_then_plain (swp_spoiled x) fun bad => sw_ite' (swp_hash _ _) swp_pure fun rid => sw_then_plain (swp_hash _ _) fun dg => ?_
  refine sw_ite' (swp_keyed x s) swp_pure fun l' => ?_
  refine sw_ite' (swp_ask (isSource_audit _ _)) swp_pure fun a => ?_
  refine sw_then_plain (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) fun before => ?_
  refine sw_then (Q := fun _ _ _ => True) (sw_step le_rfl fun _ => trivial) fun said n' b' _ => ?_
  refine swp_then (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) (fun now => ?_) n' b' fun _ => trivial
  split_ifs
  all_goals first | exact swp_modify (swp_put _ _) | exact swp_put _ _
theorem swp_act_plain (x : ByteMove G) (hx : x matches .committee .. ∨ x matches .outside .. ∨ x matches .hedge .. ∨
    x matches .abort _ ∨ x matches .sign .. ∨ x matches .refused ..) : SWPlain (act k x) := by
  cases x with
  | committee ρ data => exact swp_get fun s => swp_then (swp_hash _ _) fun _ => swp_need (swp_set swp_pure)
  | outside h ct y i j low high =>
    refine swp_get fun s => swp_then (by cases y <;> exact swp_hash _ _) fun _ => swp_need (swp_set ?_)
    exact swp_neutral trivial
  | hedge y n => exact swp_then (swp_neutral trivial) fun _ => swp_pure
  | abort c =>
    refine swp_get fun s => ?_
    rcases e : s.links[c]? with _ | l
    · exact swp_fail
    refine swp_need (swp_modify (swp_then (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) fun y => ?_))
    cases y; exacts [swp_fail, swp_pure]
  | sign c data =>
    refine swp_get fun s => ?_
    rcases e : s.links[c]? with _ | l
    · exact swp_fail
    dsimp only
    split
    swap; · exact swp_fail
    refine swp_need (swp_then (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) fun _ =>
      swp_then (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) fun y => ?_)
    cases y <;> try exact swp_fail
    exact swp_then (swp_hash _ _) fun _ => swp_set (swp_put _ _)
  | refused c o =>
    refine swp_get fun s => ?_
    rcases e : s.links[c]? with _ | l
    · exact swp_fail
    exact swp_need (swp_map (swp_mapM _ fun _ => swp_neutral trivial))
  | _ => simp at hx
theorem sw_act_reply (c : ℕ) (common private' : Bytes) : SW 1 none (act k (.reply c common private')) fun _ _ _ => True := by
  refine sw_get fun s => ?_
  rcases e : s.links[c]? with _ | l
  · exact sw_fail
  · exact sw_reply none c common private'
end

theorem sw_mapM_read {n : ℕ} {f : ι → W G α} (m : ℕ) (L : List ι)
    (hf : ∀ i c', m ≤ c' → SW n (some c') (f i) fun _ n' b' => n' = n ∧ b' = some (c' - m)) :
    ∀ c, m * L.length ≤ c → SW n (some c) (L.mapM f) fun _ n' b' => n' = n ∧ b' = some (c - m * L.length) := by
  induction L with
  | nil => intro c _; exact sw_pure ⟨rfl, by simp⟩
  | cons i L ih =>
    intro c hc
    rw [List.mapM_cons]
    have h1 : m ≤ c := by simp [List.length_cons] at hc; nlinarith
    refine sw_then (hf i c h1) fun a n' b' ⟨e1, e2⟩ => ?_
    rw [e1, e2]
    have h2 : m * L.length ≤ c - m := by simp [List.length_cons, Nat.mul_succ] at hc; omega
    refine sw_then (ih (c - m) h2) fun rs n'' b'' ⟨e1', e2'⟩ => ?_
    rw [e1', e2']
    exact sw_pure ⟨rfl, by simp [List.length_cons, Nat.mul_succ]; omega⟩
theorem parties_on_le (hG : G.Ok) (ρ : ℕ) : (G.members ρ).card ≤ 128 := by
  have inj : Set.InjOn G.point (G.members ρ) := (hG.2 ρ).1.injOn
  calc (G.members ρ).card = ((G.members ρ).image G.point).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ (Finset.Icc 1 128).card := Finset.card_le_card fun y hy => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_Icc.2 (hG.1 j)
    _ = 128 := by simp
theorem targets_len (hG : G.Ok) (t : MoulinMajority.Task G) (hold : t.partyList.length ≤ 128) (j : Party G) :
    (((t.rounds.getD 0 []).filter fun f => decide (j ∈ f.senders t)).flatMap (·.targets t j)).length ≤ 512 := by
  have sub : ∀ L : List (MoulinMajority.Field G), (((L.filter fun f => decide (j ∈ f.senders t)).flatMap (·.targets t j)).length ≤
      (L.flatMap (·.targets t j)).length) := fun L => (((List.filter_sublist (l := L))).flatMap _).length_le
  refine (sub _).trans ?_
  cases t with
  | keygen ρ =>
    simp only [Task.rounds, List.getD, List.cons_append, List.getElem?_cons_zero, Option.getD_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Field.targets, List.nil_append]
    exact (List.length_erase_le (l := (Task.keygen ρ).partyList) (a := j)).trans (hold.trans (by norm_num))
  | batch S key K =>
    rcases K with ⟨K, _ | k, w⟩ <;> simp [Task.rounds, Field.targets]
  | reshare S key ρ =>
    have hnew : (Task.reshare S key ρ).receiverList.length ≤ 128 := by
      simp only [Task.receiverList, Task.receivers, Finset.length_sort]; exact parties_on_le hG ρ
    simp only [Task.rounds, List.getD, List.getElem?_cons_zero, Option.getD_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Field.targets, List.nil_append, List.length_append]
    have := List.length_erase_le (l := (Task.reshare S key ρ).receiverList) (a := j)
    have := List.length_erase_le (l := (Task.reshare S key ρ).partyList ++ (Task.reshare S key ρ).receiverList) (a := j)
    simp only [List.length_append] at this
    omega

section
variable {k : Kit G}
theorem sw_start (j : Party G) (t : MoulinMajority.Task G) (keys : Party G → ℕ) (parts : List Bytes) (version : Bytes) (s : Wires G)
    (hL : ((({ party := j, task := t, parts := parts, runBelow := .inl 0, first := 0, keys := keys } : Link G).fields.filter
      (j ∈ ·.senders t)).flatMap (·.targets t j)).length ≤ 512) (hK : t.attempts < 256) : SW 2 none (do
      need' (version = text "moulin-m-1")
      let c ← MoulinMajority.down .count
      let .sent b ← MoulinMajority.down (.start j t) | failure
      let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
      MoulinMajority.down (.sec .source)
      let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
        let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (3 + 1568 * (G.point i - 1))).take 1568
        need' (k.K.key key)
        let some y ← MoulinMajority.down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) | failure
        pure (i, y)
      if t.attempts = 0 then MoulinMajority.down (.sec .source)
      let nonce ← MoulinMajority.down (.sec .nonce)
      let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => MoulinMajority.down (.sec .seed)
      let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
      modify fun s => { s with links := s.links ++ [l] }
      l.put s.links.length (.sent b) : W G Bytes) fun _ _ _ => True := by
  refine sw_need (sw_then_plain (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) fun c =>
    sw_then_plain (swp_plain (fun _ _ e => by cases e) fun _ _ _ e => by cases e) fun y => ?_)
  cases y <;> try exact sw_fail
  refine sw_then (Q := fun _ n' b' => n' = 1 ∧ b' = some (2 ^ 25)) (sw_source (by norm_num) ⟨rfl, rfl⟩) fun _ n' b' ⟨e1, e2⟩ => ?_
  rw [e1, e2]
  have hLc : (((({ party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys } : Link G).fields.filter
      (j ∈ ·.senders t)).flatMap (·.targets t j)).length) ≤ 512 := hL
  refine sw_then (sw_mapM_read 32 _ (fun i c' hc => sw_need (sw_then (Q := fun _ n' b' => n' = 1 ∧ b' = some (c' - 32))
      (sw_enc rfl hc fun _ => ⟨rfl, rfl⟩) fun y n'' b'' h => by cases y; exacts [sw_fail, sw_pure h])) (2 ^ 25) (by omega))
    fun sent n' b' ⟨e1, e2⟩ => ?_
  rw [e1, e2]
  have hS : (List.range (if j ∈ t.rounders then t.candidates else 0)).length ≤ 510 := by
    simp only [List.length_range, Task.candidates, Task.audits]; split_ifs <;> omega
  dsimp only
  by_cases h0 : t.attempts = 0
  · rw [if_pos h0]
    refine sw_then (Q := fun _ n' b' => n' = 0 ∧ b' = some (2 ^ 25)) (sw_source le_rfl ⟨rfl, rfl⟩) fun _ n' b' ⟨e1, e2⟩ => ?_
    rw [e1, e2]
    refine sw_then (Q := fun _ n' b' => n' = 0 ∧ b' = some (2 ^ 25 - 64)) (sw_nonce rfl (by norm_num) fun _ => ⟨rfl, rfl⟩)
      fun nonce n' b' ⟨e1, e2⟩ => ?_
    rw [e1, e2]
    refine sw_then (sw_mapM_read 64 _ (fun i c' hc => sw_seed rfl hc fun _ => ⟨rfl, rfl⟩) _ (by omega))
      fun seeds n' b' _ => ?_
    exact swp_modify (swp_put _ _) n' b' fun _ => trivial
  · rw [if_neg h0]
    refine sw_then (Q := fun _ n' b' => n' = 1 ∧ b' = some (2 ^ 25 - 32 * _ - 64))
      (sw_nonce rfl (by omega) fun _ => ⟨rfl, rfl⟩) fun nonce n' b' ⟨e1, e2⟩ => ?_
    rw [e1, e2]
    refine sw_then (sw_mapM_read 64 _ (fun i c' hc => sw_seed rfl hc fun _ => ⟨rfl, rfl⟩) _ (by omega))
      fun seeds n' b' _ => ?_
    exact swp_modify (swp_put _ _) n' b' fun _ => trivial
theorem olds_len_le (hG : G.Ok) (ρ : ℕ) (S : Finset (Party G)) (hS : S ⊆ G.members ρ) (t : MoulinMajority.Task G) (ht : t.parties = S) :
    t.partyList.length ≤ 128 := by
  simp only [Task.partyList, Finset.length_sort, ht]; exact (Finset.card_le_card hS).trans (parties_on_le hG _)
theorem sw_opening (hG : G.Ok) (j : Party G) (data : Bytes) : SW 2 none (startRun k j data) fun _ _ _ => True := by
  unfold startRun
  refine sw_get fun s => ?_
  split
  swap; · exact sw_fail
  dsimp only
  split
  swap; · exact sw_fail
  rename_i ρ _
  have hS : ∀ seats : Bytes, (G.members ρ).filter (fun i => seats.tail.contains (.ofNat 256 (G.point i))) ⊆ G.members ρ :=
    fun _ => Finset.filter_subset _ _
  split
  · exact sw_need (sw_start j _ _ _ _ s (targets_len hG _ (olds_len_le hG ρ _ subset_rfl _ rfl) j) (by simp [Task.attempts]))
  · rename_i K _ _ _
    exact sw_then_plain (swp_keyHash _) fun _ => sw_need (sw_start j _ _ _ _ s
      (targets_len hG _ (olds_len_le hG ρ _ (hS _) _ rfl) j) (by simp [Task.attempts]))
  · exact sw_then_plain (swp_keyHash _) fun _ => sw_need (sw_start j _ _ _ _ s
      (targets_len hG _ (olds_len_le hG ρ _ (hS _) _ rfl) j) (by simp [Task.attempts]))
  · split
    swap; · exact sw_fail
    exact sw_then_plain (swp_keyHash _) fun _ => sw_need (sw_start j _ _ _ _ s
      (targets_len hG _ (olds_len_le hG ρ _ (hS _) _ rfl) j) (by simp [Task.attempts]))
  · exact sw_fail
end

theorem wire_ssv' (k : Kit G) (ok : k.Ok) (x : ByteMove G) (hx : NoSrc x) (ws : Wires G) :
    SSV (realSrc x) none (Wires.answer k x ws) := by
  cases x with
  | ora z => exact fun _ => trivial
  | fn f =>
    have hf := hx f rfl
    cases f with
    | g w y =>
      refine ⟨hf, fun r => ?_⟩
      show SSV 0 none ((·, ws) <$> (if h : _ then _ else _))
      split
      · exact fun _ => trivial
      · trivial
    | hash y => exact ⟨hf, fun _ => trivial⟩
    | prf a w y => exact ⟨hf, fun _ => trivial⟩
  | committee ρ data => exact ssv_of_ssvp _ (swp_act_plain (k := k) (.committee ρ data) (by simp) 0 none (P := fun _ _ _ => True) (fun _ => trivial) ws)
  | outside h ct y i j low high =>
    exact ssv_of_ssvp _ (swp_act_plain (k := k) (.outside h ct y i j low high) (by simp) 0 none (P := fun _ _ _ => True) (fun _ => trivial) ws)
  | hedge y n => exact ssv_of_ssvp _ (swp_act_plain (k := k) (.hedge y n) (by simp) 0 none (P := fun _ _ _ => True) (fun _ => trivial) ws)
  | abort c => exact ssv_of_ssvp _ (swp_act_plain (k := k) (.abort c) (by simp) 0 none (P := fun _ _ _ => True) (fun _ => trivial) ws)
  | refused c o => exact ssv_of_ssvp _ (swp_act_plain (k := k) (.refused c o) (by simp) 0 none (P := fun _ _ _ => True) (fun _ => trivial) ws)
  | sign c data => exact ssv_of_ssvp _ (swp_act_plain (k := k) (.sign c data) (by simp) 0 none (P := fun _ _ _ => True) (fun _ => trivial) ws)
  | reply c common private' => exact ssv_of_ssvp _ (sw_act_reply (k := k) c common private' ws)
  | start j data => exact ssv_of_ssvp _ (sw_opening (k := k) ok.1 j data ws)
end Refine.MoulinMajorityFull
