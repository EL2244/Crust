import Moulin.Proof.Chain.DitherForm
import Moulin.Proof.Signer.U.ToldNest
open Common.Hop Moulin.Proof.OneKey
noncomputable section
namespace Moulin.Proof.Firm
namespace Told
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Moulin.Proof.Chain.Dither.OnCore (run run_f run_opens run_named run_unnamed run_use)
open scoped ENNReal
attribute [local irreducible] least moved first pickOffset digest
variable (C : Caps) (g : Bytes → Out)

def Marked (D : List (ℕ × Fin 4)) (l : Blocks) : Prop := ∀ e ∈ l, ∀ i, (e.2 i).stage = .done → (e.1, i) ∈ D
theorem mem_of_getL {l : Blocks} {no i τ} (h : getL l no i = some τ) : ∃ e ∈ l, e.1 = no ∧ e.2 i = τ := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [get_cons] at h
    split_ifs at h with e
    · exact ⟨b, List.mem_cons_self, e, Option.some.inj h⟩
    · obtain ⟨x, hx, k⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
theorem Marked.get {D l no i τ} (h : Marked D l) (e : getL l no i = some τ) (d : τ.stage = .done) : (no, i) ∈ D := by
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_getL e; exact h x hx i d
theorem Marked.put {D D' l no i τ} (h : Marked D l) (sub : D ⊆ D') (d : τ.stage = .done → (no, i) ∈ D') :
    Marked D' (putL l no i τ) := by
  intro x hx j k
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  split_ifs at k ⊢ with e
  · by_cases u : j = i
    · subst u; exact d (by simpa using k)
    · exact e ▸ sub (h b hb j (by simpa [update_of_ne u] using k))
  · exact sub (h b hb j k)
theorem onTry_support {V : Type} {no i} {loc : Loc V} {x y} (h : y ∈ (onTry no i loc x).support) : y = (none, x) ∨
    ∃ τ o, getL x.1.blocks no i = some τ ∧ o ∈ (loc τ x.1.mus x.2).support ∧
      y = (o.1, ⟨putL x.1.blocks no i o.2.1, o.2.2.1⟩, o.2.2.2) := by
  unfold onTry at h
  split at h
  · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact .inr ⟨_, o, ‹_›, ho, rfl⟩
  · exact .inl ((PMF.mem_support_pure_iff _ _).1 h)
def listedAfter (D : List (ℕ × Fin 4)) : (u : Use) → Option u.Value → List (ℕ × Fin 4)
  | .release no i, some _ => (no, i) :: D
  | _, _ => D
def Holds' (r : Row) (pk : PK) (set : Cover) : (u : Use) → Option u.Value × Attempts × Cover → Prop
  | .commit no i m aw sh, (some w, t, set') => ∃ τ, t.get no i = some τ ∧
      τ.stage = .opened (muOf g pk m set) w (pickOf g r pk.A set' (muOf g pk m set) (digits w aw sh))
  | _, _ => True
theorem set_support {s r pk T u x D} (k : (keys x.1.blocks).Nodup) (h : Marked D x.1.blocks) :
    ∀ y ∈ (ans (code C .set s r pk T) g u x).support,
      (keys y.2.1.blocks).Nodup ∧ Marked (listedAfter D u y.1) y.2.1.blocks ∧ Holds' g r pk x.2 u y := by
  intro y hy
  rw [set_form C g s r pk T u x k] at hy
  have same {no i τ} (e : getL x.1.blocks no i = some τ) : Marked D (putL x.1.blocks no i τ) := h.put (fun _ a => a) (h.get e)
  cases u with
  | block no a =>
    simp only [form, onBlock] at hy
    split_ifs at hy with c
    · obtain ⟨τ, hτ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      refine ⟨?_, fun e he i d => ?_, trivial⟩
      · rw [keys, List.map_append]
        exact List.Nodup.append k (List.nodup_singleton _) (List.disjoint_singleton.2 (lookup_none.1 c.1))
      · rcases List.mem_append.1 he with he | he
        · exact h e he i d
        · obtain rfl := List.mem_singleton.1 he
          exact nomatch (made_blank hτ i).2.symm.trans d
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact ⟨k, h, trivial⟩
  | commit no i m aw sh =>
    rcases onTry_support hy with rfl | ⟨τ, o, e, ho, rfl⟩
    · exact ⟨k, h, trivial⟩
    refine ⟨by rwa [keys_put], ?_⟩
    unfold first1 at ho
    split at ho
    · split_ifs at ho
      · simp only [set1, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at ho
        obtain ⟨_, ⟨w, -, v, -, rfl⟩, rfl⟩ := ho
        exact ⟨h.put (fun _ a => a) nofun, _, get_put (by_contra fun n => nomatch e.symm.trans ((get_none i).2 n)) .., rfl⟩
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨same e, trivial⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨same e, trivial⟩
  | test no i c =>
    rcases onTry_support hy with rfl | ⟨τ, o, e, ho, rfl⟩
    · exact ⟨k, h, trivial⟩
    refine ⟨by rwa [keys_put], ?_, trivial⟩
    unfold Dither.second at ho
    split at ho
    · obtain ⟨gv, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact h.put (fun _ a => a) nofun
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact same e
  | release no i =>
    rcases onTry_support hy with rfl | ⟨τ, o, e, ho, rfl⟩
    · exact ⟨k, h, trivial⟩
    refine ⟨by rwa [keys_put], ?_, trivial⟩
    unfold third at ho
    split at ho
    · split_ifs at ho
      · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact h.put (List.subset_cons_self ..) fun _ => List.mem_cons_self
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact same e
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact same e
structure Books (t : Book × Pair × State) (s : (Pair × State) × Picks) : Prop where
  state : s.1 = t.2
  A : t.1.A = t.2.2.A
  named : t.1.named = t.2.2.named.map fun n => (n.1, t.2.2.pk n.2, t.2.2.T)
  picks : s.2 = t.1.picks
  keys : (keys t.2.2.tries.blocks).Nodup
  done : Marked t.1.done t.2.2.tries.blocks
theorem books_step (x : Ask) {t s} (h : Books t s) : ∀ y ∈ (run C .set g x t.2).support,
    Books (book g t.2.2.set y.2.2.set x y.1 t.1, y.2) (y.2, noted x y.1 y.2.2 s.2) := by
  obtain ⟨⟨A', named', picks, done⟩, s₀, A, T, named, tries, set⟩ := t
  obtain ⟨σ, l⟩ := s
  obtain ⟨-, e2, e3, e4, k, hd⟩ := h
  dsimp only at e2 e3 e4 k hd
  subst e2 e3 e4
  intro y hy
  rcases x with z | ⟨cls, rho⟩ | u
  · rw [run_f] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, rfl, rfl, rfl, k, hd⟩
  · rcases named with _ | n
    · rw [run_opens] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨rfl, rfl, rfl, rfl, k, hd⟩
    · rw [run_named] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨rfl, rfl, rfl, rfl, k, hd⟩
  rcases named with _ | n
  · rw [run_unnamed] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    cases u <;> exact ⟨rfl, rfl, rfl, rfl, k, hd⟩
  rw [run_use] at hy
  obtain ⟨⟨v, t', set'⟩, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨k', hd', hp⟩ := set_support C g (x := (tries, set)) k hd _ ho
  rcases v with _ | v
  · cases u <;> exact ⟨rfl, rfl, rfl, rfl, k', hd'⟩
  cases u with
  | commit no i m aw sh =>
    obtain ⟨⟨x, gn, gr, a, e, y, st⟩, e1, e2⟩ := hp
    dsimp only at e2; subst e2
    refine ⟨rfl, rfl, rfl, ?_, k', hd'⟩
    simp only [noted, e1, book, Option.map_some, State.pk]
    cases pickOf g n.1.row A' set' (muOf g ⟨n.2, A', high T⟩ m set) (digits v aw sh) <;> rfl
  | _ => exact ⟨rfl, rfl, rfl, rfl, k', hd'⟩
theorem books_last (o : Claim) {t s} (h : Books t s) :
    closing true g o t ≤ fixed g ((· && decide (Guard true s.1)) <$> pleaded o (s.1.2, s.2)) true := by
  obtain ⟨⟨A', named', picks, done⟩, s₀, A, T, named, tries, set⟩ := t
  obtain ⟨σ, l⟩ := s
  obtain ⟨e1, e2, e3, e4, -, hd⟩ := h
  dsimp only at e1 e2 e3 e4 hd
  subst e1 e2 e3 e4
  rcases named with _ | n
  · exact zero_le
  simp only [pleaded, Option.elim_some, closing, Option.map_some, map_eq_bind, fixed_bind, bind_true, avg_bind', fixed_both]
  refine avg_le_avg fun x _ => ?_
  simp only [fixed_pure, avg_pure]
  refine le_of_le_of_eq (le_of_eq_of_le ((avg_true _).symm.trans (avg_pure _ indB)).symm (pure_ind fun k => ?_))
    ((avg_true _).symm.trans (avg_pure _ indB)).symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k ⊢
  refine ⟨k.1.1.imp_left fun ⟨y, hy, k⟩ => ⟨y, hy, k.imp_left fun off e he ey τ hτ d => off e he ey (hd.get hτ ?_)⟩, k.2⟩
  revert d; cases τ.stage <;> simp
end Told
open Shared.Games Common Moulin.Proof.Chain Moulin.Proof.Firm.Told in
theorem backs (T : Tools) : Backs := fun C B => by
  rw [joined_eq, kept, ← second_eq T]
  refine on_le _ (fun _ => Books) (fun G F F' h => ?_) (fun G x t s F F' e h => ?_) (fun G o t s e => ?_) B
  · rw [first_eq, fixed_second', fixed_map]
    refine avg_le_maps _ _ h fun y hy => ?_
    obtain ⟨s, e⟩ := start_support hy
    refine ⟨rfl, ?_⟩
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, List.nodup_nil, nofun⟩
  · obtain ⟨b, σ⟩ := t
    obtain ⟨σ', l⟩ := s
    obtain rfl : σ' = σ := e.state
    rw [nest_eq, fixed_second', listing, fixed_map]
    exact avg_le_maps _ _ h fun y hy => ⟨rfl, books_step C _ x e y hy⟩
  · rw [last_eq, fixed_second']; exact books_last _ o e
end Moulin.Proof.Firm
