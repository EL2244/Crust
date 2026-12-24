import MoulinMajority.Sealed.Adaptive.Moves.Proof.WorldOpens
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.More
/-! # Few forks lie within the budget, and the answers of the game to calls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
variable {G : Setup} {α : Type} {W : Gear G}

/-- Each process has a task that passed its tests, and so has each step under an identifier. -/
def Tested (c : Config (layered W)) : Prop := (∀ i, (c.state i).2.All fun t _ => t.Ok) ∧ ∀ t rid, Ran c.log t rid → t.Ok
theorem tidy_ok {i : Party G} {d : Desk G} (h : d.All fun t _ => t.Ok) (x) :
    Tidy (fun _ => True) (fun y => (y.2.All fun t _ => t.Ok) ∧ ∀ z ∈ y.1.mark, z.1.Ok) (d.step W i x) := by
  obtain ⟨p, t, u, parts, κ, k, -, ok, e, v⟩ | v := desk_cases (W := W) (i := i) h x
  · rw [e]
    refine Tidy.next (.ask trivial fun _ => .ask trivial fun _ => .ret trivial) fun b => ?_
    split
    · exact .ret ⟨h, nofun⟩
    exact Tidy.next (.once trivial) fun y => Tidy.next (.mapM (fun _ => .once trivial) _) fun c => .ret ⟨(v y c).1 _ h ok, by rw [(v y c).2.1]; exact nofun⟩
  · exact v.mono (fun _ _ => trivial) fun _ q => ⟨q.1, fun z m => (q.2.1 z m).elim fun _ u => u⟩
theorem Tidy.running {i : Party G} {P : α → Prop} {p : Acts G α} (h : Tidy (fun _ => True) P p) (g : Table G) (spare hedge b) :
    P (Hop.eval g ((p.via (Wish.real i spare hedge)).serve (Purse.use W i) b)).1 := by
  induction h generalizing b with
  | ret u => exact u
  | ask _ _ ih =>
    show P (Hop.eval g (Prog.serve _ (Wish.real i _ _ _ >>= _) b)).1
    rw [MoulinMajority.Sessions.serve_bind', eval_bind]; exact ih ..
theorem tested_step (g) (x) {c : Config (layered W)} (h : Tested c) : ∀ y ∈ (fixed g ((model W).answer x c)).support, Tested y.2 := by
  intro y m
  cases x with
  | oracle z => cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | ideal _ x => rw [Model.answer] at m; split_ifs at m <;> cases (PMF.mem_support_pure_iff ..).1 m <;> exact h
  | corrupt i =>
    cases (PMF.mem_support_pure_iff ..).1 m
    split_ifs
    exacts [⟨h.1, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim nofun fun m => h.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩, h]
  | step i run x =>
    rw [Model.answer] at m; split_ifs at m
    swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact h
    have u := Tidy.running (W := W) (i := i) (tidy_ok (W := W) (i := i) (h.1 i) x) g (c.state i).1.1.1 (c.state i).1.1.2 (c.state i).1.2
    replace m : y ∈ ((PMF.pure ()).bind fun _ => fixed g (Prog.serve _ (onOracles (_ <$> running W i (c.state i) x)) c.shared >>= _)).support := m
    rw [PMF.pure_bind, serve_link, Functor.map_map, bind_map_left, fixed_bind, fixed_eval g (noDraw_running ..), PMF.pure_bind, running, eval_map] at m
    cases (PMF.mem_support_pure_iff ..).1 m
    refine ⟨fun j => ?_, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim (fun e' => ?_) fun m => h.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩
    · by_cases e : j = i
      · subst e; simp only [update_self]; exact u.1
      · exact (congrArg (fun s : (layered W).State => s.2.All _) (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ c.state)).mpr (h.1 j)
    · injection e' with _ _ _ e' _; exact u.2 _ (e' ▸ e)
theorem tested_serve (g) (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) {c : Config (layered W)} (h : Tested c) :
    ∀ y ∈ (fixed g (p.serve (model W).answer c)).support, Tested y.2 := by
  induction p generalizing c with
  | ret a => exact fun y m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun y m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b h y m
  | ask x k ih =>
    intro y m
    replace m : y ∈ (fixed g ((model W).answer x c >>= fun r => (k r.1).serve (model W).answer r.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨r, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ (tested_step g x h r u) y m
theorem Forked.budget {c : Config (layered W)} {e : ℕ → ℕ} (few : ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) (s : Tested c)
    (h : Forked c.log e) : Budget c.log := by
  refine ⟨h.1, fun t rid m => ?_⟩
  have ok := s.2 t rid m
  by_contra u
  have sub : t.signers ⊆ (if t matches .batch .. then t.signers else everyone t) := by
    cases t
    exacts [subset_union_left, Subset.refl _, subset_union_left]
  have : t.signers ⊆ (G.members t.committee ∩ ({j | c.log.Corrupt j} : Finset (Party G))) ∪ {j ∈ t.signers | ¬ c.log.Corrupt j ∧ ¬ (ages c.log j rid).Nodup} := fun j v => by
    by_cases b : c.log.Corrupt j
    exacts [mem_union_left _ (mem_inter.2 ⟨(signers_enough ok).1 v, mem_filter.2 ⟨mem_univ _, b⟩⟩),
      mem_union_right _ (mem_filter.2 ⟨v, b, fun g => u ⟨j, by cases t <;> exact sub v, b, g⟩⟩)]
  have := ((card_le_card this).trans (card_union_le ..)).trans (add_le_add (h.1 t.committee) (show _ ≤ e t.committee by convert h.2 t rid m))
  have := (signers_enough ok).2; have := few _ (ok.2.1.mono ok.1)
  omega
theorem borne_holds : Borne := fun G W α e g A _ few y m h => by
  rw [play_eq, fixed_bind] at m
  obtain ⟨z, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  refine h.budget few (tested_serve g _ ?_ y m)
  simp only [start', fixed_map, fixed_bind, fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at u
  obtain ⟨_, ⟨_, -, _, -, _, -, rfl⟩, rfl⟩ := u
  exact ⟨fun _ _ _ v => (by cases v), fun _ _ ⟨_, _, _, _, _, _, v, _⟩ => by cases v⟩
theorem oraclesPassed : OraclesPassed := fun _ _ _ _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
