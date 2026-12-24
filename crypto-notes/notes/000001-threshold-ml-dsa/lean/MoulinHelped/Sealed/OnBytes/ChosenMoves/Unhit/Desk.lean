import MoulinHelped.Sealed.OnBytes.ChosenMoves.Unhit.Place
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Order
import MoulinHelped.Sealed.OnBytes.Unhit.Desk
/-! # The steps of a machine lie on lines, with key runs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.NoHit (later_take depth_zero aged)
variable {G : Setup} {α β : Type} {K : MoulinHelped.Kem}

def heeded : Octet G → Bool
  | .inr (.inl _) | .inr (.inr (.inl (.hash _))) | .inr (.inr (.inl (.draw ..))) | .inr (.inr (.inl (.nonce ..))) => true | _ => false
def opening64 : (z : Octet G) → Octet.Ans G z → Dig
  | .inr (.inl f), y => fun k => bytesOf f y k
  | .inr (.inr (.inl (.hash _))), y | .inr (.inr (.inl (.draw ..))), y | .inr (.inr (.inl (.nonce ..))), y => y
  | _, _ => 0
abbrev Notes (G : Setup) := Hop.Seen (Octet.Ans G)
def Has (L : Notes G) (z : Octet G) (v : Dig) : Prop := ∃ e ∈ L, e.1 = z ∧ opening64 e.1 e.2 = v
theorem Has.mono {L L' : Notes G} {x v} (h : Has L x v) (s : L ⊆ L') : Has L' x v := let ⟨e, m, u⟩ := h; ⟨e, s m, u⟩
theorem Has.eq {L : Notes G} (a : Hop.Apart opening64 L) {x x' v} (h : Has L x v) (h' : Has L x' v) : x = x' :=
  let ⟨e, m, u, w⟩ := h; let ⟨e', m', u', w'⟩ := h'; u.symm.trans ((a e m e' m' (w.trans w'.symm)).trans u')
/-- Each end of the program meets P, beside the log of its heeded calls. -/
def Logs : Octets G β → Notes G → (β → Notes G → Prop) → Prop
  | .ret a, L, P => P a L
  | .draw _ k, L, P => ∀ b, Logs (k b) L P
  | .ask z k, L, P => ∀ y, Logs (k y) (if heeded z then ⟨z, y⟩ :: L else L) P
theorem Logs.leaves {p : Octets G β} {L P} (h : Logs p L P) : Leaves (fun r => P r.1 r.2) (p.serve (logger heeded) L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun y => ih y (h y)
theorem Logs.bind {p : Octets G α} {f : α → Octets G β} {L P Q} (h : Logs p L P) (h' : ∀ a L', P a L' → Logs (f a) L' Q) : Logs (p >>= f) L Q := by
  induction p generalizing L with
  | ret a => exact h' _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun y => ih y (h y)
theorem Logs.mono {p : Octets G β} {L} {P Q : β → Notes G → Prop} (h : Logs p L P) (u : ∀ a L', P a L' → Q a L') : Logs p L Q := by
  induction p generalizing L with
  | ret a => exact u _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun y => ih y (h y)
theorem Logs.grow {p : Octets G β} {P} (h : Leaves P p) {L₀ L : Notes G} (s : L₀ ⊆ L) : Logs p L fun a L' => L₀ ⊆ L' ∧ P a := by
  induction p generalizing L with
  | ret a => exact ⟨s, h⟩
  | draw q k ih => exact fun b => ih b (h b) s
  | ask z k ih => exact fun y => ih y (h y) (by split; exacts [List.subset_cons_of_subset _ s, s])
theorem Logs.both {p : Octets G β} {L P Q} (h : Logs p L P) (h' : Leaves Q p) : Logs p L fun a L' => P a L' ∧ Q a := by
  induction p generalizing L with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun y => ih y (h y) (h' y)
variable {pk : Party G → Bytes}
theorem logs_hash (x : Raw) (L : Notes G) : Logs (value pk (.hash x)) L fun v L' => L ⊆ L' ∧ Has L' (oct pk (.hash x)) v := by
  show Logs ((input pk (.hash x)).elim (.ask (.inr (.inr (.inl (.hash x)))) .ret) fun f => (fun y => cutSpot (.hash x) (bytesOf f y)) <$> fn f) L _
  cases e : input pk (.hash x) <;> exact fun y => ⟨List.subset_cons_self .., _, .head _, by simp [oct, e], rfl⟩
theorem logs_draw (h s) (L : Notes G) : Logs (value pk (.draw h s)) L fun v L' => L ⊆ L' ∧ Has L' (oct pk (.draw h s)) v := by
  show Logs ((input pk (.draw h s)).elim (.ask (.inr (.inr (.inl (.draw h s)))) .ret) fun f => (fun y => cutSpot (.draw h s) (bytesOf f y)) <$> fn f) L _
  cases e : input pk (.draw h s) <;> exact fun y => ⟨List.subset_cons_self .., _, .head _, by simp [oct, e], rfl⟩
theorem logs_nonce (u i p) (L : Notes G) : Logs (value pk (.nonce u i p)) L fun v L' => L ⊆ L' ∧ Has L' (oct pk (.nonce u i p)) v := by
  show Logs ((input pk (.nonce u i p)).elim (.ask (.inr (.inr (.inl (.nonce u i p)))) .ret) fun f => (fun y => cutSpot (.nonce u i p) (bytesOf f y)) <$> fn f) L _
  cases e : input pk (.nonce u i p) <;> exact fun y => ⟨List.subset_cons_self .., _, .head _, by simp [oct, e], rfl⟩
theorem logs_cohort (y : Bytes) (L : Notes G) : Logs (fn (hashIn "cohort" [y])) L fun v L' => L ⊆ L' ∧ Has L' (cohortAt y) v :=
  fun _ => ⟨List.subset_cons_self .., _, .head _, rfl, funext fun k => dif_pos k.2⟩
theorem leaves_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (η : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) :
    Leaves (fun r => P r.1) (p.serve η s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask z k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r.1 (h r.1) r.2

variable (K pk) (i : Party G) (ks : (Party G → Dig) × Dig)
def runs (q : Acts G β) (b : RealKem.Purse G) (l : Tops) : Octets G ((β × RealKem.Purse G) × Tops) :=
  ((q.via (Wish.real i ks.1 ks.2)).serve (RealKem.Purse.use K i) b).serve (serve pk) l
def Acted (q : Acts G β) (L : Notes G) (P : β → Notes G → Prop) : Prop := ∀ b l, Logs (runs K pk i ks q b l) L fun r L' => P r.1.1 L'
/-- The identifier is the hash of the task and of nonces that hold the own one. -/
def Began (L : Notes G) (a : Proc G) : Prop := ∃ u : Party G → Dig, u i = a.nonce ∧ Has L (oct pk (.hash (.rid a.parts ((placed a.t (everyone a.t)).map u)))) a.rid
/-- The process has passed the tests of its start, and its nonce comes from its draw. -/
def Drew (L : Notes G) (a : Seat G) : Prop := Seated pk K i a.proc.t a.proc.parts a.about ∧ (∃ v, Has L (cohortAt a.about.1) v ∧ a.proc.parts.getD 3 [] = List.ofFn v) ∧
  (∃ u, Has L (oct pk (.draw ks.2 a.proc.source)) u ∧ Has L (oct pk (.nonce u i (a.proc.source.1 % 2 ^ 64))) a.proc.nonce) ∧ (a.proc.depth ≠ 0 → Began pk i L a.proc)
variable {K pk i ks}
theorem Acted.bind {q : Acts G α} {f : α → Acts G β} {L P Q} (h : Acted K pk i ks q L P) (h' : ∀ a L', P a L' → Acted K pk i ks (f a) L' Q) : Acted K pk i ks (q >>= f) L Q := fun b l => by
  rw [runs, Hop.via_bind, Common.serve_seq, Common.serve_seq]
  exact (h b l).bind fun r L' u => h' _ _ u _ _
theorem Acted.mono {q : Acts G α} {L} {P Q : α → Notes G → Prop} (h : Acted K pk i ks q L P) (u : ∀ a L', P a L' → Q a L') : Acted K pk i ks q L Q :=
  fun b l => (h b l).mono fun _ _ => u _ _
theorem Acted.grow {q : Acts G α} {P} (h : Leaves P q) {L₀ L : Notes G} (s : L₀ ⊆ L) : Acted K pk i ks q L fun a L' => L₀ ⊆ L' ∧ P a :=
  fun _ _ => Logs.grow (P := fun r : (α × RealKem.Purse G) × Tops => P r.1.1) (leaves_served (P := fun r : α × RealKem.Purse G => P r.1) (leaves_served (leaves_via h _) _ _) _ _) s
theorem Acted.ret {a : α} {L} {P : α → Notes G → Prop} (h : P a L) : Acted K pk i ks (pure a) L P := fun _ _ => h
theorem Acted.ite {c : Prop} [Decidable c] {p q : Acts G α} {L P} (h : c → Acted K pk i ks p L P) (h' : ¬ c → Acted K pk i ks q L P) : Acted K pk i ks (if c then p else q) L P := by
  split; exacts [h ‹_›, h' ‹_›]
theorem acted_hash (κ x L) : Acted K pk i ks (old κ (want (.hash x))) L fun v L' => L ⊆ L' ∧ Has L' (oct pk (.hash x.raw)) v := fun _ l =>
  Logs.bind (P := fun r L' => L ⊆ L' ∧ Has L' (oct pk (.hash x.raw)) r.1) (p := (·, l) <$> value pk (.hash x.raw)) ((logs_hash _ L).bind fun _ _ u => u) fun _ _ u => u
theorem acted_nonce (κ s L) : Acted K pk i ks (wish (.old κ (.nonce s))) L fun v L' => L ⊆ L' ∧ ∃ u, Has L' (oct pk (.draw ks.2 s)) u ∧ Has L' (oct pk (.nonce u i (s.1 % 2 ^ 64))) v := fun b l => by
  refine Logs.bind (P := fun r L' => L ⊆ L' ∧ Has L' (oct pk (.draw ks.2 s)) r.1) (p := (·, l) <$> value pk (.draw ks.2 s)) ((logs_draw _ _ L).bind fun _ _ u => u) fun r L₁ u₁ => ?_
  refine Logs.bind (P := fun r' L' => L₁ ⊆ L' ∧ Has L' (oct pk (.nonce r.1 i (s.1 % 2 ^ 64))) r'.1) (p := (·, r.2) <$> value pk (.nonce r.1 i (s.1 % 2 ^ 64)))
    ((logs_nonce _ _ _ L₁).bind fun _ _ u => u) fun r' L₂ u₂ => ?_
  exact ⟨List.Subset.trans u₁.1 u₂.1, r.1, u₁.2.mono u₂.1, u₂.2⟩
theorem Drew.mono {L L' : Notes G} {a} (h : Drew K pk i ks L a) (u : L ⊆ L') : Drew K pk i ks L' a :=
  ⟨h.1, let ⟨x, y, z⟩ := h.2.1; ⟨x, y.mono u, z⟩, let ⟨x, y, z⟩ := h.2.2.1; ⟨x, y.mono u, z.mono u⟩, fun d => let ⟨x, y, z⟩ := h.2.2.2 d; ⟨x, y, z.mono u⟩⟩
abbrev Dense (G : Setup) : Prop := ∀ ρ, (G.members ρ).image G.point = Icc 1 #(G.members ρ)
theorem Drew.source (hG : G.Ok) (dense : Dense G) (c : i ∉ G.corrupt) {L : Notes G} (A : Hop.Apart opening64 L) {a b} (h : Drew K pk i ks L a) (h' : Drew K pk i ks L b)
    (d : a.proc.depth ≠ 0) (d' : b.proc.depth ≠ 0) (e : a.proc.rid = b.proc.rid) : a.proc.source = b.proc.source := by
  obtain ⟨u, hu, x⟩ := h.2.2.2 d; obtain ⟨u', hu', x'⟩ := h'.2.2.2 d'
  obtain ⟨e₁, e₂⟩ := rid_eq (Has.eq A x (e ▸ x'))
  obtain ⟨v, y, z⟩ := h.2.1; obtain ⟨v', y', z'⟩ := h'.2.1
  cases List.ofFn_injective (z.symm.trans (e₁ ▸ z'))
  have ab := cohort_eq (lists_short hG h.1.2.2.2.1) (Has.eq A y y')
  have n : a.proc.nonce = b.proc.nonce := hu.symm.trans ((at_place (mem_placed.2 h.1.1) (mem_placed.2 h'.1.1) (one_place dense h.1 (e₁ ▸ h'.1) c ab) e₂).trans hu')
  obtain ⟨w, y, z⟩ := h.2.2.1; obtain ⟨w', y', z'⟩ := h'.2.2.1
  cases nonce_eq (Has.eq A z (n ▸ z'))
  exact draw_eq (Has.eq A y y')
theorem batch_replied (t : Task G) (m : Memory G) (share rid w r handed tags) : Leaves (fun y => y.2.1.batch.isSome = m.batch.isSome) (replied i t m share rid w r handed tags) := by
  have on' {t : Task G} {m' : Memory G} {c} (a p) (e : m'.batch.isSome = c := by rfl) : Leaves (fun y => y.2.1.batch.isSome = c) (onward t m' a p) :=
    Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => e
  unfold replied; split
  · refine Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
    rcases y with _ | y | p
    exacts [rfl, rfl, on' _ _]
  · rename_i e
    refine Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
    rcases y with _ | y | p
    · exact rfl
    · exact rfl
    rw [e]
    cases p with
    | done κ =>
      show Leaves _ (entered ..); unfold entered; dsimp only; split
      exacts [on' _ _, on' _ _, rfl]
    | _ => exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
  · exact rfl
def Same (a b : Seat G) : Prop := b.proc.t = a.proc.t ∧ b.proc.source = a.proc.source ∧ b.proc.nonce = a.proc.nonce ∧ b.proc.parts = a.proc.parts ∧ b.about = a.about ∧
  b.proc.rid = a.proc.rid ∧ b.proc.memory.batch.isSome = a.proc.memory.batch.isSome
theorem same_reply (a : Seat G) (r handed tags sum list own) : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) (a.reply i (wire K G) r handed tags sum list own) := by
  have any {γ} (p : Acts G γ) {f : γ → Acts G (Result G)} (h : ∀ u, Leaves (fun y => ∀ z ∈ y, Same a z.2.1) (f u)) :
      Leaves (fun y => ∀ z ∈ y, Same a z.2.1) (p >>= f) := Hop.leaves_bind (Hop.leaves_true _) fun u _ => h u
  have either {c : Prop} [Decidable c] {p q : Acts G (Result G)} (h : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) p) (h' : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) q) :
      Leaves (fun y => ∀ z ∈ y, Same a z.2.1) (if c then p else q) := by split; exacts [h, h']
  have drop : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) a.drop := fun _ u => by cases u; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have tail (th : Dig) (v : Vals) : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) (do
      let y ← (replied i a.proc.t a.proc.memory a.share a.proc.rid v r handed tags).via (a.needs i (wire K G) a.proc.th)
      let p := { a.proc with th := th, past := r :: a.proc.past, memory := y.2.1 }
      let .sent m := y.1.1 | a.ends y.2.1
      let last := Departs i p.t ∧ p.depth = 5
      let z ← old a.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf (wire K G)) m 0 (← a.tags i (wire K G) (faceOf p.memory 0) th m))))
      pure (some (.sealed z, { a with proc := { p with live := ¬ last } },
        y.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩)))) := by
    refine Hop.leaves_bind (leaves_via (batch_replied ..) _) fun y hy => ?_
    dsimp only; split
    · exact any _ fun _ => any _ fun _ _ u => by cases u; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hy⟩
    · exact fun _ u => by cases u; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine any _ fun _ => either drop (either ?_ ?_)
  all_goals exact any _ fun _ => either drop (any _ fun th => either (any _ fun v => tail th v) (any _ fun v => tail th v))
theorem acted_take {a : Seat G} {L : Notes G} (h : Drew K pk i ks L a) (armed) (x : Given G) :
    Acted K pk i ks (a.take i (wire K G) armed x) L fun y L' => L ⊆ L' ∧ ∀ z ∈ y, Drew K pk i ks L' z.2.1 ∧ (z.2.1.proc.source = a.proc.source ∧ z.2.1.proc.t = a.proc.t) ∧
      (a.proc.depth ≠ 0 → z.2.1.proc.depth ≠ 0 ∧ z.2.1.proc.rid = a.proc.rid) := by
  have r := List.Subset.refl L
  have later {q : Acts G (Result G)} (u : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) q) : Acted K pk i ks q L fun y L' => L ⊆ L' ∧ ∀ z ∈ y, Drew K pk i ks L' z.2.1 ∧
      (z.2.1.proc.source = a.proc.source ∧ z.2.1.proc.t = a.proc.t) ∧ (a.proc.depth ≠ 0 → z.2.1.proc.depth ≠ 0 ∧ z.2.1.proc.rid = a.proc.rid) :=
    (Acted.grow u r).mono fun y L' u => ⟨u.1, fun z m => by
      obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := u.2 z m
      have d : z.2.1.proc.depth = 0 ↔ a.proc.depth = 0 := by rw [depth_zero, depth_zero, e₇]
      exact ⟨by simpa only [Drew, Began, e₁, e₂, e₃, e₄, e₅, e₆, ne_eq, d] using h.mono u.1, ⟨e₂, e₁⟩, fun v => ⟨mt d.1 v, e₆⟩⟩⟩
  have keep {γ δ} (q : Acts G γ) {f : γ → Acts G δ} {L₂ L₃ : Notes G} (u : L₂ ⊆ L₃) {P}
      (k : ∀ y L₄, L₂ ⊆ L₄ → Acted K pk i ks (f y) L₄ P) : Acted K pk i ks (q >>= f) L₃ P := (Acted.grow (Hop.leaves_true q) u).bind fun y L₄ v => k y L₄ v.1
  have none' : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) (pure none : Acts G (Result G)) := nofun
  have drop : Leaves (fun y => ∀ z ∈ y, Same a z.2.1) a.drop := fun _ u => by cases u; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases x with
  | greet nonces cts list own =>
    rw [Seat.take]; split_ifs with kr
    swap; · exact later none'
    refine keep _ r fun _ L₁ u₁ => ?_
    split
    · exact .ret ⟨u₁, fun z m => by cases m; exact ⟨h.mono u₁, ⟨rfl, rfl⟩, fun v => (v kr.2.1).elim⟩⟩
    rename_i ok
    refine (acted_hash _ _ L₁).bind fun rid L₂ u₂ => keep _ (List.Subset.refl _) fun _ _ u => keep _ u fun _ _ u => keep _ u fun _ L₄ u => ?_
    have w := List.Subset.trans (List.Subset.trans u₁ u₂.1) u
    have := h.mono w
    exact .ret ⟨w, fun z m => by
      cases m
      exact ⟨⟨this.1, this.2.1, this.2.2.1, fun _ => ⟨nonces, not_not.1 (not_or.1 ok).2, u₂.2.mono u⟩⟩, ⟨rfl, rfl⟩, fun v => (v kr.2.1).elim⟩⟩
  | layer x =>
    unfold Seat.take; dsimp only
    refine Acted.ite (fun bt => ?_) fun _ => ?_
    swap
    · split
      · split; exacts [later (same_reply a _ _ _ _ _ _), later none']
      · split; exacts [later drop, later none']
      · exact later none'
    by_cases hx : x matches .first ..
    swap
    · refine later (Hop.leaves_bind (leaves_via (later_take a.proc armed x (by cases x <;> first | exact hx | exact nofun)) _) fun y u z m => ?_)
      obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
      obtain ⟨⟨e₁, e₂, e₃, e₄⟩, e₅, e₆⟩ := u q rfl
      exact ⟨e₁, e₂, e₃, e₄, rfl, e₅, e₆⟩
    cases x <;> try cases hx
    rename_i nonces list
    have pl : placed a.proc.t (everyone a.proc.t) = a.proc.t.parties.sort (· ≤ ·) := by
      revert bt; cases a.proc.t <;> simp [placed, everyone, Task.receivers]
    have seq {γ δ} (q : Steps G γ) (f : γ → Steps G δ) : old a.ring (q >>= f) = old a.ring q >>= fun y => old a.ring (f y) := Hop.via_bind ..
    refine Acted.bind (P := fun y L' => L ⊆ L' ∧ ∀ z ∈ y, Drew K pk i ks L' { a with proc := z.2 } ∧ (z.2.source = a.proc.source ∧ z.2.t = a.proc.t) ∧
      (a.proc.depth ≠ 0 → z.2.depth ≠ 0 ∧ z.2.rid = a.proc.rid)) ?_ fun y L' u => .ret ⟨u.1, fun z m => by
        obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 m; exact u.2 q rfl⟩
    unfold Proc.take; split
    · exact .ret ⟨r, nofun⟩
    dsimp only; split_ifs with d
    swap; · exact .ret ⟨r, nofun⟩
    unfold Proc.begin
    rw [seq]
    refine keep _ r fun _ L₁ u₁ => ?_
    split
    · exact .ret ⟨u₁, fun z m => by cases m; exact ⟨h.mono u₁, ⟨rfl, rfl⟩, fun v => (v d).elim⟩⟩
    rename_i ok
    rw [seq]
    refine (acted_hash _ _ L₁).bind fun rid L₂ u₂ => ?_
    rw [seq]; refine keep _ (List.Subset.refl _) fun _ _ u => ?_
    rw [seq]; refine keep _ u fun _ _ u => ?_
    rw [seq]; refine keep _ u fun _ _ u => ?_
    rw [seq]; refine keep _ u fun _ _ u => ?_
    rw [seq]; refine keep _ u fun _ L₄ u => ?_
    have w := List.Subset.trans (List.Subset.trans u₁ u₂.1) u
    have := h.mono w
    exact .ret ⟨w, fun z m => by
      cases m
      exact ⟨⟨this.1, this.2.1, this.2.2.1, fun _ => ⟨nonces, not_not.1 (not_or.1 ok).2, by rw [pl]; exact u₂.2.mono u⟩⟩, ⟨rfl, rfl⟩, fun v => (v d).elim⟩⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit
