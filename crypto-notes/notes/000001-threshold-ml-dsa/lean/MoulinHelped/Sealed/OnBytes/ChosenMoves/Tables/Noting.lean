import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Whole
/-! # The names that a machine notes and uses -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable {T : Site} {K : MoulinHelped.Kem} {w : Pinned G} {N N' : List Made} {W : Wire G} {i : Party G} {a : Seat G}
def Noted (N : List Made) (h : Handle G) : Prop := h.bare.1 ∈ N
def Ringed (N : List Made) (κ : Ring G) : Prop := ∀ j, ∀ h ∈ κ j, Noted N h
/-- The name of the hash in part n, as one of committee ρ. -/
def nameAt (parts : List Bytes) (n ρ : ℕ) : Made := ⟨(parts.getD n []).drop 2, 0, ρ, ρ⟩
def Spans (N : List Made) (t : Task G) (parts : List Bytes) : Prop := nameAt parts 3 t.committee ∈ N ∧ (t matches .reshare .. → nameAt parts 6 (target t) ∈ N)
abbrev Atomic (T : Site) (w : Pinned G) (parts : List Bytes) (ρ ρ' : ℕ) : Prop := (further (G := G) w.1 (w.top T) (.context parts ρ ρ')).isSome
def Hashing (T : Site) (w : Pinned G) (N : List Made) : Wish G → Prop
  | .context parts ρ ρ' => Atomic T w parts ρ ρ' ∧ nameAt parts 3 ρ ∈ N ∧ nameAt parts 6 ρ' ∈ N | .cohort y ρ => Lists w.1 y ρ | _ => False
abbrev Plain (N : List Made) : Wish G → Prop := Named' (Noted N) fun d => Spans N d.t d.parts
def noteW : (x : Wish G) → x.Ans → List Made → List Made
  | .context _ ρ ρ', y, N => ⟨List.ofFn y, 0, ρ, ρ'⟩ :: N | .cohort _ ρ, y, N => ⟨List.ofFn y, 0, ρ, ρ⟩ :: N | _, _, N => N
def Walk (T : Site) (w : Pinned G) : Acts G β → List Made → (β → List Made → Prop) → Prop
  | .ret a, N, U => U a N
  | .draw _ k, N, U => ∀ b, Walk T w (k b) N U
  | .ask x k, N, U => (Hashing T w N x ∨ Plain N x) ∧ ∀ y, Walk T w (k y) (noteW x y N) U
variable {U : α → List Made → Prop} {U' : β → List Made → Prop}
theorem Walk.bind {p : Acts G α} {f : α → Acts G β} (h : Walk T w p N U) (h' : ∀ a N, U a N → Walk T w (f a) N U') : Walk T w (p >>= f) N U' := by
  induction p generalizing N with
  | ret a => exact h' a N h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem note_same {x : Wish G} (h : Plain N x) (y) : noteW x y N = N := by cases x <;> first | rfl | exact h.elim
theorem Runs.walk {V : α → Prop} {p : Acts G α} {f : α → Acts G β} (h : Runs (Plain N) V p) (h' : ∀ a, V a → Walk T w (f a) N U') : Walk T w (p >>= f) N U' := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨.inr h.1, fun y => (note_same h.1 y).symm ▸ ih y (h.2 y)⟩
theorem Runs.walked {V : α → Prop} {p : Acts G α} (h : Runs (Plain N) V p) (h' : ∀ a, V a → U a N) : Walk T w p N U := bind_pure p ▸ h.walk h'
theorem Walk.ite {c : Prop} {_ : Decidable c} {p q : Acts G α} (h : c → Walk T w p N U) (h' : ¬ c → Walk T w q N U) : Walk T w (if c then p else q) N U := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem Ringed.free {κ : Ring G} (h : Ringed N κ) : Free (Plain N) κ := ⟨fun _ => h, fun j _ _ _ => h j, fun _ => trivial, fun _ _ => trivial⟩
theorem Ringed.mono {κ : Ring G} (h : Ringed N κ) (s : N ⊆ N') : Ringed N' κ := fun j x m => s (h j x m)
theorem Spans.mono {t : Task G} {parts} (h : Spans N t parts) (s : N ⊆ N') : Spans N' t parts := ⟨s h.1, fun r => s (h.2 r)⟩
def Fine (T : Site) (w : Pinned G) (N : List Made) (t : Task G) (parts : List Bytes) : Prop :=
  Spans N t parts ∧ ∀ S key ρ', t = .reshare S key ρ' → Atomic T w parts key.committee ρ'
def SeatOk (T : Site) (w : Pinned G) (N : List Made) (a : Seat G) : Prop := Ringed N a.ring ∧ Fine T w N a.proc.t a.proc.parts
def DeskOk (T : Site) (w : Pinned G) (N : List Made) (d : Desk G) : Prop := (∀ p, ∀ a ∈ d.procs p, SeatOk T w N a) ∧ ∀ y ∈ d.named, Ringed N y.2.2.2
theorem DeskOk.mono {d : Desk G} (h : DeskOk T w N d) (s : N ⊆ N') : DeskOk T w N' d :=
  ⟨fun p a m => ⟨(h.1 p a m).1.mono s, (h.1 p a m).2.1.mono s, (h.1 p a m).2.2⟩, fun y m => (h.2 y m).mono s⟩
theorem walk_context {t : Task G} {parts} (h : Fine T w N t parts) :
    Walk T w (contextOf t parts) N fun cx N' => N ⊆ N' ∧ ⟨cx, 0, t.committee, target t⟩ ∈ N' := by
  cases t with
  | reshare S key ρ' => exact ⟨.inl ⟨h.2 _ _ _ rfl, h.1.1, h.1.2 rfl⟩, fun y => ⟨List.subset_cons_self .., List.mem_cons_self⟩⟩
  | _ => exact ⟨List.Subset.refl _, h.1.1⟩
theorem walk_take (h : SeatOk T w N a) (armed x) : Walk T w (a.take i W armed x) N fun y N' => N ⊆ N' ∧ ∃ κ, Ringed N' κ ∧ Remains a κ y := by
  have F := h.1.free
  cases x with
  | layer x => exact (runs_layer F armed x).walked fun y u => ⟨List.Subset.refl _, _, h.1, u⟩
  | greet nonces cts list own =>
    refine Walk.ite (fun _ => ⟨.inr trivial, fun _ => Walk.ite (fun _ => ?_) fun _ => ?_⟩) fun _ => ⟨List.Subset.refl _, _, h.1, fun _ m => by cases m⟩
    · exact ⟨List.Subset.refl _, _, h.1, runs_drop (P := Any)⟩
    refine (F.any _).walk fun rid _ => (F.any _).walk fun th _ => (walk_context h.2).bind fun cx N' u => ?_
    have r : Ringed N' ⟨fun j => let z := W.sealed (listing a.proc.t a.about j) j (a.sent j); let n : Made := ⟨cx, z.2, a.proc.t.committee, target a.proc.t⟩
        if j ∈ mates i a.proc.t then some (if i < j then (n, z.1, cts j) else (n, cts j, z.1)) else a.ring j, a.ring.new⟩ := fun j x m => by
      dsimp only at m
      split_ifs at m
      exacts [by cases m; exact u.2, by cases m; exact u.2, (h.1.mono u.1) j x m]
    exact (runs_needs (a := ⟨_, _, _, _, _⟩) r.free _ _).walk fun y _ => ⟨u.1, _, r, fun z m => by cases m; exact ⟨rfl, rfl, rfl, nofun⟩⟩
theorem walk_give {d : Desk G} (h : DeskOk T w N d) (p x) : Walk T w (d.give i W p x) N fun y N' => DeskOk T w N' y.2 := by
  unfold Desk.give
  cases e : d.procs p with
  | none => exact h
  | some a =>
    refine (walk_take (h.1 p a e) _ x).bind fun r N' ⟨s, κ, k, u⟩ => ?_
    rcases r with _ | ⟨v, b, y⟩
    · exact h.mono s
    obtain ⟨e₁, e₂, e₃, e₄⟩ := u _ rfl
    refine ⟨fun q c m => ?_, fun z m => (List.mem_append.1 m).elim ((h.mono s).2 z) fun m => ?_⟩
    · by_cases n : q = p
      · subst n
        cases (update_self ..).symm.trans m
        exact ⟨e₁ ▸ k, by dsimp only at e₂ e₃ ⊢; rw [e₂, e₃]; exact ((h.mono s).1 q a e).2⟩
      · exact (h.mono s).1 q c ((update_of_ne n ..).symm.trans m)
    · obtain ⟨r, n, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m)
      exact fun j x m => (e₄ r n j).elim (fun v => by rw [v] at m; cases m) fun v => k j x (v ▸ m)
theorem DeskOk.erase {d : Desk G} (h : DeskOk T w N d) (p) : DeskOk T w N (d.erase p) := by
  refine ⟨fun q a m => ?_, h.2⟩
  by_cases z : q = p
  · subst z
    simp only [Desk.erase, update_self, Option.mem_def, Option.map_eq_some_iff] at m
    obtain ⟨b, e, rfl⟩ := m
    exact h.1 q b e
  · simp only [Desk.erase, update_of_ne z] at m
    exact h.1 q a m
theorem DeskOk.either {d : Desk G} (h : DeskOk T w N d) (p) (c : Prop) [Decidable c] : DeskOk T w N (if c then d.erase p else d) := by
  split; exacts [h.erase p, h]
theorem holds_ring {d : Desk G} (h : DeskOk T w N d) {t parts y} (e : d.holds i W t parts = some y) :
    Ringed N y.2 ∧ (W.shape parts t.committee (target t)).map (·.1) = some (bare t) := by
  obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  refine ⟨?_, by rw [s, ← c]; rfl⟩
  split at e
  · split_ifs at e
    · obtain ⟨z, l, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨p, q, u, -⟩ := List.lookup_eq_some_iff.1 l
      cases e; exact h.2 (x.2, z) (by rw [u]; simp)
    · cases e; exact nofun
  · cases e; exact nofun
/-- What the order of a start has tested. -/
def Tested (T : Site) (w : Pinned G) (t : Task G) (parts : List Bytes) (about : Bytes × Bytes) : Prop := Brief parts ∧ Brief [encode parts] ∧ Lists w.1 about.1 t.committee ∧
  Lists w.1 about.2 (target t) ∧ Tells (G := G) (w.top T) (parts.getD 3 []) t.committee ∧ (t matches .reshare .. → Tells (G := G) (w.top T) (parts.getD 6 []) (target t) ∧ t.committee ≠ target t)
theorem walk_step {d : Desk G} (h : DeskOk T w N d) {o} (b : ∀ p t s parts about, o = .inr (.start p t s parts about) → Tested T w t parts about) :
    Walk T w (d.step i (wire K G) o) N fun y N' => DeskOk T w N' y.2 := by
  rcases o with c | ⟨p, t, s, parts, about⟩ | ⟨p, p'⟩ | ⟨p, x⟩ | ⟨p, y⟩
  · cases c <;> exact h
  · simp only [Desk.step]
    split
    swap; · exact h
    rename_i y e
    obtain ⟨r, sh⟩ := holds_ring h e
    replace b := b _ _ _ _ _ rfl
    refine Walk.ite (fun c => ⟨.inl b.2.2.1, fun u => ⟨.inl b.2.2.2.1, fun v => ?_⟩⟩) fun _ => h
    have s' : N ⊆ (⟨List.ofFn v, 0, target t, target t⟩ : Made) :: ⟨List.ofFn u, 0, t.committee, t.committee⟩ :: N := fun _ m => .tail _ (.tail _ m)
    refine Walk.ite (fun _ => h.mono s') fun n => ⟨.inr (r.mono s'), fun _ => ?_⟩
    have n := of_decide_eq_true (not_not.1 n)
    have cov : Spans (⟨List.ofFn v, 0, target t, target t⟩ :: ⟨List.ofFn u, 0, t.committee, t.committee⟩ :: N) t parts :=
      ⟨by rw [nameAt, n.1]; exact .tail _ (.head _), fun q => by have := n.2; rw [if_pos (by cases t <;> first | rfl | cases q)] at this; rw [nameAt, this.2]; exact .head _⟩
    refine (runs_mapM _ fun _ => by exact ⟨by cases t <;> exact cov, fun _ => trivial⟩).walk fun _ _ => ⟨fun q a m => ?_, (h.mono s').2⟩
    by_cases z : q = p
    swap; · exact (h.mono s').1 q a ((update_of_ne z ..).symm.trans m)
    subst z
    cases (update_self ..).symm.trans m
    refine ⟨r.mono s', cov, fun S key ρ' t' => ?_⟩
    dsimp only at t'; subst t'
    exact Option.isSome_iff_exists.2 ⟨_, if_pos ⟨S, ⟨0, 0, key.committee, 0, 0⟩, rfl, b.1, b.2.1, sh, b.2.2.2.2.1, fun _ => b.2.2.2.2.2 rfl⟩⟩
  · show DeskOk T w N (if _ then _ else _)
    split_ifs
    swap; · exact h
    refine ⟨fun q a m => ?_, h.2⟩
    by_cases z : q = p'
    · subst z; exact h.1 p a ((update_self q (d.procs p) d.procs).symm.trans m)
    · exact h.1 q a ((update_of_ne z ..).symm.trans m)
  · exact walk_give h p x
  · refine Runs.walk (V := Any) ?_ fun x _ => (walk_give h p x).bind fun _ _ u => DeskOk.either u p _
    cases e : d.procs p
    exacts [trivial, runs_reads (h.1 p _ e).1.free y]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
