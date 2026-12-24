import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingEarly
import MoulinMajority.Sealed.Keys.Proof.FlowingLate
/-! # The private cells get their last names, and changed streams are the true table plus a difference -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Sealed.Keys.Flow (shift_law)
variable {m : ℕ} {b : Book G}

inductive Late (used : List (Name G)) (free : Name G → Prop) (first sure : Dig × Pr G → Option (Option (Handle G))) : BoxAt G → At G → Prop
  | side {z} : Plain z → Late used free first sure (.inr z) z
  | base y x : Late used free first sure (.inl (.base y x)) (baseAt y x)
  | key {h rid p} : first (rid, p) = some h → Late used free first sure (.inl (.name (.inl (h, rid, p)))) (.inl (.inl (.key rid p)))
  | run {h rid p} : first (rid, p) ≠ some h → .inl (h, rid, p) ∈ used ∨ free (.inl (h, rid, p)) →
      Late used free first sure (.inl (.name (.inl (h, rid, p)))) (.inl (.inr (.run h rid p)))
  | flow {h rid x y p} : pairOf x y = p → sure (rid, p) = some h → Late used free first sure (.inl (.own (.inl (h, rid, p)) (.inl (x, y)))) (.inl (.inr (.flow rid x y)))
  | off {h rid x y p} : pairOf x y = p → sure (rid, p) ≠ some h → .inl (h, rid, p) ∈ used →
      Late used free first sure (.inl (.own (.inl (h, rid, p)) (.inl (x, y)))) (.inl (.inr (.off h rid x y)))
  | wide i u th : Late used free first sure (.inl (.own (.inr (i, u, th)) (.inr ()))) (.inl (.inr (.wide i u th)))
def Book.Late (b : Book G) := Flow.Late b.used b.Free b.first b.sure
theorem late_pairs (b : Book G) : Many.Pairs (Boxed G) (Below G) b.Late := by
  refine ⟨fun u v => by cases u <;> cases v <;> first | rfl | contradiction, fun {a b z} u v => ?_, fun u => ?_⟩
  · generalize e : z = z' at v
    cases u with
    | side n => cases v with
      | side => rw [e]
      | base => exact (base_plain _ _ (e ▸ n)).elim
      | _ => subst e; exact n.elim
    | base y x => cases v with
      | side n => exact (base_plain _ _ (e ▸ n)).elim
      | base => obtain ⟨rfl, rfl⟩ := base_inj e; rfl
      | _ => cases x <;> cases e
    | key u => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | key v => cases e; cases u.symm.trans v; rfl
      | _ => cases e
    | run => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | run => cases e; rfl
      | _ => cases e
    | flow w u => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | flow w' v => cases e; cases w.symm.trans w'; cases u.symm.trans v; rfl
      | _ => cases e
    | off w => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | off w' => cases e; cases w.symm.trans w'; rfl
      | _ => cases e
    | wide => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | wide => cases e; rfl
      | _ => cases e
  · cases u with
    | base y x => cases x <;> rfl
    | _ => rfl
theorem late_grow (b b' : Book G) (u : Moves b b') (z z') (h : b.Late z z') : b'.Late z z' := by
  cases h with
  | side n => exact .side n
  | base => exact .base ..
  | key e => exact .key (u.first _ _ e)
  | run e c => exact .run (fun w => (u.first' _ _ w).elim e fun w => c.elim w.1 w.2) (c.imp (u.used ·) (u.free _))
  | flow w e => exact .flow w (u.sure _ _ e)
  | off w e c => exact .off w (fun w => (u.sure' _ _ w).elim e (· c)) (u.used c)
  | wide => exact .wide ..
theorem late_eq {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) (e : b.shown = []) :
    lazy (boxedLaw G) (runOut p (joint true) ([], [])) (fun _ => none) true = lazy (belowLaw G) (p.via (after false)) (fun _ => none) true := by
  refine e ▸ simulated (r := Book.Late) late_pairs late_grow (fun _ a _ => by cases a <;> rfl) (fun b a u T T' K K' i next => ?_) h _ _
    (kin_start (late_pairs _) e)
  have p := late_pairs b
  cases a with
  | cell z => exact i.side p u (.side u) next
  | ask y x =>
    simp only [joint, Law.nest, boxing, Prog.serve, Many.low, if_true]
    split
    · next q e => have v := List.find?_some e; exact (u q (List.mem_of_find?_eq_some e) (by simpa using v)).elim
    · exact i.base p (.base y x) next
  | run h rid q first =>
    cases first
    · exact i.read p (.run (fun w => nomatch u.2.2 w) (u.1.imp_left fun o => by obtain ⟨z, c, e⟩ := List.mem_map.1 o; exact e ▸ i.out z c)) (not_seedy nofun)
        (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
    · exact i.read p (.key (u.2.1 rfl)) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
  | seeds k => exact i.seeds u next
  | flow h rid x y sure =>
    cases sure
    · exact i.read p (.off rfl (fun w => nomatch u.2.2 w) u.1.1) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
    · exact i.read p (.flow rfl (u.2.1 rfl)) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
  | wide k => exact i.read p (.wide k.1 k.2.1 k.2.2) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
  | «show» k =>
    rcases k with ⟨h, rid, q⟩ | k
    · exact i.read p (.run (u.2 _ _ rfl) (.inl u.1.1)) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
        fun n T T' i => next n T T' (i.show u.1.1 nofun)
    · exact i.head u.1.1 fun n T T' i e => next n T T' (i.show u.1.1 fun _ w => by cases w; exact e)

/-! ## The difference -/
def Shifted (T T' : Tab (Below G)) : Prop := (∀ z, (∀ h rid a b, z ≠ .inl (.inr (.off h rid a b))) → T z = T' z) ∧
  ∀ h rid a b, T (.inl (.inr (.off h rid a b))) = none ∧ T' (.inl (.inr (.off h rid a b))) = none ∨
    ∃ f u : PairStreams, T' (.inl (.inr (.flow rid a b))) = some f ∧ T' (.inl (.inr (.off h rid a b))) = some u ∧ T (.inl (.inr (.off h rid a b))) = some (f + u)
theorem Shifted.read {T T' : Tab (Below G)} (h : Shifted T T') (z : At G) (n : ∀ h rid a b, z ≠ .inl (.inr (.off h rid a b)))
    {k k' : Below G z → Low G Bool} (next : ∀ v T T', Shifted T T' → T' z = some v → lazy (belowLaw G) (k v) T true ≤ lazy (belowLaw G) (k' v) T' true) :
    lazy (belowLaw G) (.ask z k) T true ≤ lazy (belowLaw G) (.ask z k') T' true := by
  have e := h.1 z n
  rcases u : T' z with _ | v
  swap; · rw [lazy_ask_some k (e.trans u), lazy_ask_some k' u]; exact next v T T' h u
  rw [lazy_new k (e.trans u), lazy_new k' u]
  refine avg_le_avg fun v _ => next v _ _ ⟨fun y m => ?_, fun h' rid a b => ?_⟩ (put_self ..)
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.1 y m
  · rw [put_ne _ _ (n _ _ _ _).symm, put_ne _ _ (n _ _ _ _).symm]
    exact (h.2 h' rid a b).imp_right fun ⟨f, w, e₁, e₂⟩ => ⟨f, w, (put_ne _ _ fun c => by subst c; rw [u] at e₁; cases e₁).trans e₁, e₂⟩
theorem idle_read (z : At G) (p : Low G Bool) (T : Tab (Below G)) : lazy (belowLaw G) p T true = lazy (belowLaw G) (.ask z fun _ => p) T true := by
  rcases u : T z with _ | v
  exacts [by rw [lazy_new _ u, fill_true p u], by rw [lazy_ask_some _ u]]
theorem summed_le {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) : ∀ T T', Shifted T T' →
    lazy (belowLaw G) (p.via (after false)) T true ≤ lazy (belowLaw G) (p.via (after true)) T' true := by
  induction h with
  | ret => exact fun _ _ _ => le_rfl
  | draw _ ih => exact fun T T' i => (lazy_drawn ..).trans_le ((avg_le_avg fun c u => ih c u T T' i).trans_eq (lazy_drawn ..).symm)
  | move _ _ ih => exact ih
  | @ask b a K u _ h =>
    intro T T' i
    show lazy _ (after false a >>= _) T true ≤ lazy _ (after true a >>= _) T' true
    cases a with
    | cell z => exact i.read z (fun _ _ _ _ e => by subst e; exact u) fun v T T' i _ => h v T T' i
    | ask y x => exact i.read (baseAt y x) (by cases x <;> nofun) fun v T T' i _ => h _ T T' i
    | seeds k => exact i.read (seedsAt k) nofun fun v T T' i _ => h v T T' i
    | wide k => exact i.read (.inl (.inr (.wide k.1 k.2.1 k.2.2))) nofun fun v T T' i _ => h v T T' i
    | run h' rid p first =>
      cases first
      exacts [i.read (.inl (.inr (.run h' rid p))) nofun fun v T T' i _ => h v T T' i, i.read (.inl (.inl (.key rid p))) nofun fun v T T' i _ => h v T T' i]
    | «show» k =>
      cases k with
      | inl k => exact i.read (.inl (.inr (.run k.1 k.2.1 k.2.2))) nofun fun v T T' i _ => h v T T' i
      | inr k => exact i.read (seedsAt k) nofun fun v T T' i _ => h _ T T' i
    | flow h' rid x y sure =>
      cases sure
      swap; · exact i.read (.inl (.inr (.flow rid x y))) nofun fun v T T' i _ => h v T T' i
      rw [idle_read (.inl (.inr (.flow rid x y)))]
      refine i.read (.inl (.inr (.flow rid x y))) nofun fun f T T' i e => ?_
      let z : At G := .inl (.inr (.off h' rid x y))
      show lazy _ (.ask z fun u : PairStreams => (K u).via (after false)) T true ≤ lazy _ (.ask z fun u : PairStreams => (K (f + u)).via (after true)) T' true
      rcases i.2 h' rid x y with ⟨u, u'⟩ | ⟨f', w, e₁, e₂, e₃⟩
      swap; · cases e.symm.trans e₁; rw [lazy_ask_some _ e₃, lazy_ask_some _ e₂]; exact h _ _ _ i
      rw [lazy_new _ u, lazy_new _ u']
      refine le_of_eq_of_le (congrArg (avg · _) (shift_law (A := PairStreams) f).symm) ((avg_map ..).trans_le (avg_le_avg fun o _ => ?_))
      refine h (f + o) _ _ ⟨fun c m => by rw [put_ne _ _ (m _ _ _ _), put_ne _ _ (m _ _ _ _)]; exact i.1 c m, fun h₂ rid₂ a b => ?_⟩
      by_cases c : (.inl (.inr (.off h₂ rid₂ a b)) : At G) = .inl (.inr (.off h' rid x y))
      · cases c; exact .inr ⟨f, o, by rw [put_ne _ _ (by nofun)]; exact e, put_self .., put_self ..⟩
      · rw [put_ne _ _ c, put_ne _ _ c, put_ne _ _ (by nofun)]; exact i.2 ..
end MoulinMajority.Adaptive.Sealed.Keys.Flow
