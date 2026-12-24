import Refine.MoulinSealedBound.Chosen.Proof.KeyDefs
import Refine.MoulinSealedBound.Proof.ValuesRuns
/-! # The values of wishes -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Sealed.OnBytes (others at')
open MoulinMajority.Sessions (pairOf)
variable {G : Setup} {α : Type}
variable {β : Type}
namespace Machine
variable (M : Machine G) (b : Purse G)
/-- A program over the oracles and the KEM, on the purse b. -/
def low (p : Real G α) : α × Purse G := Hop.eval M.oracle (p.serve (Purse.use M.X.K M.i) b)
theorem low_bind (p : Real G α) (f : α → Real G β) : M.low b (p >>= f) = M.low (M.low b p).2 (f (M.low b p).1) :=
  (congrArg (Hop.eval M.oracle) (Law.serve_bind ..)).trans (Hop.eval_bind ..)
theorem low_then {p : Real G α} {a b'} (h : M.low b p = (a, b')) (f : α → Real G β) : M.low b (p >>= f) = M.low b' (f a) := by rw [low_bind, h]
theorem low_map {p : Real G α} {a b'} (h : M.low b p = (a, b')) (f : α → β) : M.low b (f <$> p) = (f a, b') := M.low_then b h fun x => pure (f x)
theorem low_pure (a : α) : M.low b (pure a) = (a, b) := rfl
theorem oracle_old (κ nm l) (z) : M.oracle (.inl z) = (M.under b κ nm l).oracle z := by
  have e : (fun z => Hop.eval M.octet (.ask (.inl z) .ret : Making.Octets G _)) = (M.under b κ nm l).octet := funext fun z => by rcases z with z | z | z <;> rfl
  show Hop.eval M.octet (((M.T.setting M.pk).oracle z).via _) = _
  rw [Hop.eval_via, e]
  rcases z with z | x
  · rfl
  · cases x <;> rfl
theorem low_point (κ nm l) (x : Point G) : M.low b (point x) = ((M.under b κ nm l).point x, b) := Prod.ext (M.oracle_old b κ nm l (.inr x)) rfl
theorem low_more (x : More G) : M.low b (Sealed.OnBytes.Chosen.more x) = (M.more x, b) := rfl
theorem low_secret (j c) : M.low b (kem (.secret j c)) = (M.secret b j c, b) := rfl
theorem low_key (j h) : M.low b (Sealed.OnBytes.Chosen.keyOf M.i M.spare j h) = (M.keyAt b j h, b) := by
  cases h with
  | none => rfl
  | some h => rw [Sealed.OnBytes.Chosen.keyOf, keyAt]; split <;> rfl
theorem low_via (p : Prog (Sealed.OnBytes.Oracle G) (Sealed.OnBytes.Oracle.Ans G) α) (κ nm l) :
    M.low b (p.via fun z => .ask (.inl (.inl z)) .ret) = (Hop.eval (M.under b κ nm l).oracle p, b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact (ih _).trans (by rw [Hop.eval_ask, ← M.oracle_old b κ nm l z])
theorem low_mapM {γ : Type} (f : γ → Real G β) (u : γ → β) (h : ∀ a, M.low b (f a) = (u a, b)) (l : List γ) : M.low b (l.mapM f) = (l.map u, b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, low_bind, h, ih, low_pure, List.map_cons]
theorem lookup_self {γ : Type} (u : Party G → γ) {l : List (Party G)} {j} (m : j ∈ l) : (l.map fun j => (j, u j)).lookup j = some (u j) := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    by_cases c : j = a
    · subst c; simp
    · rw [List.map_cons, List.lookup_cons, show (j == a) = false by simpa using c]; exact ih ((List.mem_cons.1 m).resolve_left c)
theorem mapM_congr {Q γ δ : Type} {R : Q → Type} {f f' : γ → Prog Q R δ} {l : List γ} (h : ∀ a ∈ l, f a = f' a) : l.mapM f = l.mapM f' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, h a (by simp), ih fun x m => h x (by simp [m])]
/-- A call reads the keys of its peers alone. -/
theorem real_congr (i : Party G) {k k' : Party G → Dig} (hedge) (x : Want G) (h : ∀ j ∈ peers i x, k j = k' j) : Want.real i k hedge x = Want.real i k' hedge x := by
  cases x with
  | runKey j | tag j | check j => rw [Want.real, Want.real, h j (List.mem_singleton_self _)]
  | expects v j => rw [Want.real, Want.real, h j (List.mem_singleton_self _)]
  | close l v s last m =>
    simp only [Want.real]
    rw [mapM_congr (f := fun j => at' (.keyed (k j) (.mark l i j v))) (f' := fun j => at' (.keyed (k' j) (.mark l i j v))) fun j m => by rw [h j m],
      mapM_congr (f := fun j => at' (.keyed (k j) (.mark l j i v))) (f' := fun j => at' (.keyed (k' j) (.mark l j i v))) fun j m => by rw [h j m]]
  | due v s y =>
    simp only [Want.real]
    rw [mapM_congr (f := fun j => at' (.keyed (k j) (.mark .view j i v))) (f' := fun j => at' (.keyed (k' j) (.mark .view j i v))) fun j m => by rw [h j m]]
  | _ => rfl
theorem low_old (κ nm l x) : M.low b (Wish.real M.i M.spare M.hedge (.old κ x)) = ((M.under b κ nm l).asks x, b) := by
  rw [Wish.real, low_bind, M.low_mapM b _ (fun j => (j, M.keyAt b j (κ j))) fun j => by
    rw [map_eq_pure_bind, low_bind, low_key]; rfl]
  dsimp only
  rw [M.low_via b _ κ nm l, real_congr M.i (k' := fun j => M.keyAt b j (κ j)) M.hedge x fun j m => by rw [lookup_self _ m]; rfl]
  rfl
theorem low_secretOf (s) : M.low b (Sealed.OnBytes.Chosen.secretOf M.i M.hedge s) = ((M.under b (fun _ => none) [] []).secret s, b) :=
  (M.low_then b (M.low_point b (fun _ => none) [] [] _) _).trans (M.low_point b (fun _ => none) [] [] _)
theorem low_flow (j h rid out) : M.low b (Wish.real M.i M.spare M.hedge (.flow j h rid out)) = (let x := if out then (M.i, j) else (j, M.i); let F := M.under b (fun _ => h) [] []
    update (F.point (.streams (F.runKey j rid) x.1 x.2)) .online (M.more (.pad (M.keyAt b j h) rid x.1 x.2)), b) :=
  (M.low_then b (M.low_key b j h) _).trans ((M.low_then b (M.low_point b (fun _ => h) [] [] _) _).trans
    ((M.low_then b (M.low_point b (fun _ => h) [] [] _) _).trans (M.low_then b (M.low_more b _) _)))
attribute [local irreducible] Sealed.OnBytes.Chosen.wideOf in
theorem low_wide (s th) : M.low b (Wish.real M.i M.spare M.hedge (.wide s th)) =
    (Sealed.OnBytes.Chosen.wideOf (M.more (.wide (M.more (.source ((M.under b (fun _ => none) [] []).asks (.seeds s th) 0))))), b) := by
  rw [Wish.real, M.low_then b (M.low_secretOf b s), M.low_then b (M.low_point b (fun _ => none) [] [] _), M.low_then b (M.low_more b _), Fixed.asks_seeds]
  exact M.low_map b (M.low_more b (.wide _)) Sealed.OnBytes.Chosen.wideOf
theorem low_send (s t j) : M.low b (Wish.real M.i M.spare M.hedge (.send s t j)) =
    (let m := M.more (.coins ((M.under b (fun _ => none) [] []).secret s) t M.i j); let y := encaps M.X.K (b.pk j) m
      if j ∈ G.corrupt then (pad m, b) else (y.1, { b with made := b.made ++ [((j, y.1), y.2)] })) :=
  (M.low_then b (M.low_secretOf b s) _).trans ((M.low_then b (M.low_more b _) _).trans (by dsimp only; split <;> rfl))
theorem runs_ask (x : Wish G) (k : x.Ans → Acts G α) : M.runs b (.ask x k) =
    M.runs (M.low b (x.real M.i M.spare M.hedge)).2 (k (M.low b (x.real M.i M.spare M.hedge)).1) := M.low_bind b _ _
theorem runs_wish (x : Wish G) : M.runs b (wish x) = M.low b (x.real M.i M.spare M.hedge) := M.runs_ask b x _
theorem runs_bind (p : Acts G α) (f : α → Acts G β) : M.runs b (p >>= f) = M.runs (M.runs b p).2 (f (M.runs b p).1) := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact ih _ b
  | ask x k ih => exact (M.runs_ask b x _).trans ((ih _ _).trans (by rw [M.runs_ask b x k]))
def sends : Wish G → Bool | .send .. => true | _ => false
theorem low_keeps (x : Wish G) (h : ¬ sends x) : (M.low b (x.real M.i M.spare M.hedge)).2 = b := by
  cases x with
  | old κ x => rw [M.low_old b κ [] []]
  | cts c => rfl
  | send => exact (h rfl).elim
  | flow => rw [low_flow]
  | wide => rw [low_wide]
  | cohort => rfl
theorem runs_plain (p : Acts G α) (h : Law.Calls (· matches .send ..) p 0) (n : NoDraw p) : M.runs b p = (Hop.eval (M.asks b) p, b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact n.elim
  | ask x k ih =>
    have c : ¬ sends x := fun u => by
      cases x with
      | send => exact Nat.not_succ_le_zero 0 h.1
      | _ => cases u
    rw [runs_ask, M.low_keeps b x c, ih _ (by simpa using h.2 _) (n _), Hop.eval_ask, asks, runs_wish]
theorem runs_grows (p : Acts G α) : (M.runs b p).2.seed = b.seed ∧ (M.runs b p).2.pk = b.pk ∧ b.made <+: (M.runs b p).2.made := by
  induction p generalizing b with
  | ret a => exact ⟨rfl, rfl, List.prefix_rfl⟩
  | draw q k ih => exact ih _ b
  | ask x k ih =>
    rw [runs_ask]
    by_cases c : sends x
    · obtain ⟨s, t, j, rfl⟩ : ∃ s t j, x = .send s t j := by
        cases x with
        | send => exact ⟨_, _, _, rfl⟩
        | _ => cases c
      rw [low_send]
      dsimp only
      split
      · exact ih _ b
      obtain ⟨u, v, w⟩ := ih _ _
      exact ⟨u, v, (List.prefix_append ..).trans w⟩
    · rw [M.low_keeps b x c]; exact ih _ b
variable {b} {b' : Purse G}
theorem lookup_grows (h : b.made <+: b'.made) {y} (u : (b.made.lookup y).isSome) : b'.made.lookup y = b.made.lookup y := by
  obtain ⟨r, e⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 u
  rw [← e, List.lookup_append, hv]; rfl
theorem keyAt_grows (s : b'.seed = b.seed) (h : b.made <+: b'.made) {κ : Ring G} (o : M.Owns b κ) (j) : M.keyAt b' j (κ j) = M.keyAt b j (κ j) := by
  rcases e : κ j with _ | x
  · rfl
  · have own : M.secret b' M.i (x.from j M.i) = M.secret b M.i (x.from j M.i) := by rw [secret, secret, if_pos rfl, if_pos rfl, s]
    rw [keyAt, keyAt, own]
    split
    · rfl
    next n =>
    have : M.secret b' j (x.from M.i j) = M.secret b j (x.from M.i j) := by
      unfold secret; split_ifs with c
      · rw [s]
      · rw [lookup_grows h (o j c n x e)]
    rw [this]
end Machine
theorem wishes : WishPart := fun _ M b => ⟨fun _ p n h => M.runs_plain b p h n, fun _ p => M.runs_grows b p,
  fun κ nm l x => by rw [Machine.asks, M.runs_wish, M.low_old b κ nm l],
  fun b' κ s h o => ⟨fun j c n x e => (Machine.lookup_grows h (o j c n x e)).symm ▸ o j c n x e, fun nm l => by
    have : M.under b' κ nm l = M.under b κ nm l := by unfold Machine.under; rw [funext (M.keyAt_grows s h o)]
    exact ⟨this, fun y => by rw [Machine.inside, this]; rfl⟩⟩⟩
theorem further : FurtherPart := fun _ M b => ⟨fun c => by rw [Machine.asks, M.runs_wish]; exact congrArg Prod.fst (M.low_point b _ [] [] _),
  fun j h rid out => by rw [Machine.asks, M.runs_wish, M.low_flow], fun s th => by rw [Machine.asks, M.runs_wish, M.low_wide],
  fun s t j => by rw [M.runs_wish, M.low_send]⟩
end Refine.MoulinSealedBound.Chosen
