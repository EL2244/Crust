import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingBase
/-! # The reads before the step are the early box, and lawful reads are fair calls of the box -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
variable {m : ℕ} {b : Book G}

theorem base_inj {y y' : Dig} {x x' : Rest G} (e : baseAt y x = baseAt y' x') : y = y' ∧ x = x' := by
  rcases x with _ | _ <;> rcases x' with _ | _ <;> cases e <;> exact ⟨rfl, rfl⟩
theorem base_side (y : Dig) (x : Rest G) : ¬ Side (baseAt y x) := by cases x <;> exact id
theorem side_seedy {z : At G} (h : Side z) : ¬ Seedy (.inr z) ∧ ¬ Seedy' z :=
  ⟨fun ⟨_, e⟩ => by rcases e with e | e <;> cases e; exact h, fun ⟨_, e⟩ => by cases e; exact h⟩
theorem not_seedy {c : Many.Spot Dig (Name G) (Rest G)} (h : ∀ k, c ≠ .name (.inr k)) : ¬ Seedy (.inl c) := fun ⟨k, e⟩ => by
  rcases e with e | e <;> cases e; exact h k rfl
section
variable {r : BoxAt G → At G → Prop} {T : Tab (Boxed G)} {T' : Tab (Below G)} (i : Kin r b T T') (p : Many.Pairs (Boxed G) (Below G) r)
include i p
theorem Kin.side {z} (h : Side z) (e : r (.inr z) z) {k k'}
    (next : ∀ v T T', Kin r b T T' → lazy (boxedLaw G) (k v) T true = lazy (belowLaw G) (k' v) T' true) :
    lazy (boxedLaw G) (.ask (.inr z) k) T true = lazy (belowLaw G) (.ask z k') T' true :=
  i.read p e (side_seedy h).1 (side_seedy h).2 (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
theorem Kin.base {y x} (e : r (.inl (.base y x)) (baseAt y x)) {k : Rest.Ans G x → _} {k' : Rest.Ans G x → _}
    (next : ∀ v T T', Kin r b T T' → lazy (boxedLaw G) (k v) T true = lazy (belowLaw G) (k' v) T' true) :
    lazy (boxedLaw G) (.ask (.inl (.base y x)) k) T true = lazy (belowLaw G) (readBase y x >>= k') T' true := by
  cases x
  all_goals exact i.read p e (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
end
inductive Early : BoxAt G → At G → Prop
  | side {z} : Side z → Early (.inr z) z
  | base y x : Early (.inl (.base y x)) (baseAt y x)
  | name h rid p n : Early (.inl (.name (.inl (h, rid, p, n)))) (.inl (.inr (.run h rid p n)))
theorem early_pairs : Many.Pairs (Boxed G) (Below G) Early := by
  refine ⟨fun u v => by cases u <;> cases v <;> rfl, fun {a b z} u v => ?_, fun u => ?_⟩
  · generalize e : z = z' at v
    cases u with
    | side n => cases v with
      | side => rw [e]
      | base => exact (base_side _ _ (e ▸ n)).elim
      | name => subst e; exact n.elim
    | base y x => cases v with
      | side n => exact (base_side _ _ (e ▸ n)).elim
      | base => obtain ⟨rfl, rfl⟩ := base_inj e; rfl
      | name => cases x <;> cases e
    | name => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | name => cases e; rfl
  · cases u with
    | base y x => cases x <;> rfl
    | _ => rfl
theorem early_eq {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) (e : b.shown = []) :
    lazy (boxedLaw G) (runOut p (joint false) ([], [])) (fun _ => none) true = lazy (belowLaw G) (p.via before) (fun _ => none) true := by
  refine e ▸ simulated (r := fun _ => Early) (fun _ => early_pairs) (fun _ _ _ _ _ u => u) (fun _ _ _ => rfl) (fun b a u T T' K K' i next => ?_) h _ _
    (kin_start early_pairs e)
  have run (h rid p n) {k : Dig → _} {k' : Dig → _} (next : ∀ v T T', Kin Early b T T' → lazy (boxedLaw G) (k v) T true = lazy (belowLaw G) (k' v) T' true) :=
    i.read early_pairs (.name h rid p n) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
  cases a with
  | cell z => exact i.side early_pairs u.1 (.side u.1) next
  | ask y x => exact i.base early_pairs (.base y x) next
  | run h rid p n => exact run h rid p n next
  | seeds k => exact i.seeds u next
  | flow h rid x y R =>
    exact run h rid _ _ fun n T T' i => i.base early_pairs (.base n (.inl (nums h R x y))) fun f T T' i =>
      i.side early_pairs (z := padAt ..) trivial (.side trivial) fun p => next (crossed f p)
  | pad => exact i.side early_pairs (z := padAt ..) trivial (.side trivial) next
  | source k => exact i.head u.1 (K' := fun n => readBase n (.inr ()) >>= K') fun n T T' i _ => i.base early_pairs (.base n (.inr ())) fun y T T' i => next y T T' i.source
  | wide k =>
    exact i.head u.1 (K' := fun n => readBase n (.inr ()) >>= fun y => call (widerAt y) >>= K') fun n T T' i _ => i.base early_pairs (.base n (.inr ())) fun y T T' i =>
      i.side early_pairs (z := widerAt y) trivial (.side trivial) next
  | wider y => exact i.side early_pairs (z := widerAt y) trivial (.side trivial) next
  | «show» k =>
    rcases k with ⟨h, rid, p, n⟩ | k
    · exact run h rid p n fun n T T' i => next n T T' (i.show u.1.1 nofun)
    · exact i.head u.1.1 fun n T T' i e => next n T T' (i.show u.1.1 fun _ w => by cases w; exact e)

/-! ## Fair calls -/
structure Ghosts (b : Book G) (g : Many.Ghost (Name G)) : Prop where
  (nodup : g.d.Nodup) (used : g.d ⊆ b.used) (out : g.out = b.shown.map (·.1)) (dead : ∀ k ∈ g.dead, b.Free k)
theorem Ghosts.grown {g} (i : Ghosts b g) {k} (u : k ∈ b.used ∧ b.used.length ≤ m) : (k ∉ g.dead ∧ (MoulinMajority.Sealed.Many.grown g.d k).length ≤ m) ∧
    (MoulinMajority.Sealed.Many.grown g.d k).Nodup ∧ MoulinMajority.Sealed.Many.grown g.d k ⊆ b.used := by
  have sub : MoulinMajority.Sealed.Many.grown g.d k ⊆ b.used := fun a w => (Many.mem_grown.1 w).elim (i.used ·) (· ▸ u.1)
  exact ⟨⟨fun c => (i.dead k c).1 u.1, ((Many.grown_nodup i.nodup k).subperm sub).length_le.trans u.2⟩, Many.grown_nodup i.nodup k, sub⟩
theorem fair {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) : ∀ g, Ghosts b g →
    Many.Fair (fun _ _ => True) fits m (runOut p boxing b.shown) g fun _ _ => True := by
  induction h with
  | ret => intros; trivial
  | draw _ ih => exact fun g i c u => ih c u g i
  | move u _ ih => exact fun g i => u.shown ▸ ih g ⟨i.nodup, fun _ c => u.used (i.used c), u.shown ▸ i.out, fun k c => u.free k (i.dead k c)⟩
  | @ask b a k u _ ih =>
    intro g i
    rw [runOut_ask]
    cases a with
    | cell | ask | seeds | pad | wider => exact ⟨trivial, fun y => ih _ g i⟩
    | run h rid p =>
      refine ⟨u.1.imp (i.out ▸ id) fun f c => f.1 (i.used c), fun y => ih y _ ?_⟩
      rw [Many.Ghost.next]; split_ifs with c
      exacts [i, ⟨i.nodup, i.used, i.out, List.forall_mem_cons.2 ⟨u.1.resolve_left fun o => c (i.out ▸ o), i.dead⟩⟩]
    | flow => obtain ⟨a, b, c⟩ := i.grown u.1; exact ⟨⟨a.1, a.2, trivial, _, _, _, rfl, rfl, rfl⟩, fun y => ⟨trivial, fun p => ih (crossed y p) _ ⟨b, c, i.out, i.dead⟩⟩⟩
    | source => obtain ⟨a, b, c⟩ := i.grown u; exact ⟨⟨a.1, a.2, trivial, trivial⟩, fun y => ih y _ ⟨b, c, i.out, i.dead⟩⟩
    | wide => obtain ⟨a, b, c⟩ := i.grown u; exact ⟨⟨a.1, a.2, trivial, trivial⟩, fun _ => ⟨trivial, fun y => ih y _ ⟨b, c, i.out, i.dead⟩⟩⟩
    | «show» => obtain ⟨a, b, c⟩ := i.grown u.1; exact ⟨a, fun y => ih y _ ⟨b, c, by simp [Many.Ghost.next, Book.next, i.out], i.dead⟩⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
