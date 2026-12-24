import RobustTables.Proof.Luck.RarePlan
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # Keys that show too early

The coordinator and the cheaters together list all keys that the coordinator has tested against tags. If one of them is a true key that must be shut,
this list wins the game on shut keys. -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Keys

section General
variable {Q α β : Type} {R : Q → Type}
theorem calls_map {o : Q → Bool} (f : α → β) {c : Prog Q R α} {n : ℕ} (h : Law.Calls o c n) : Law.Calls o (f <$> c) n := by
  induction c generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_map {P : β → Prop} (f : α → β) (h : ∀ a, P (f a)) (c : Prog Q R α) : Leaves P (f <$> c) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
/-- With all cells fixed, the table stays. -/
theorem all_fixed (ν : (z : Q) → PMF (R z)) (g : (z : Q) → R z) (c : Prog Q R α) (T : Tab R) :
    lawWith (mixed ν (fun _ => True) g) c T = (fixed g c).map (·, T) := by
  induction c with
  | ret a => exact (PMF.pure_map (fun x => (x, T)) a).symm
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, fixed, mixed, if_true, PMF.pure_bind, ih]
theorem pr_map (H : Bytes → Out) (W : α → Prop) (c : P α) :
    ENNReal.ofReal ((Env.fixed H : Hashing).Pr (W <$> c)) = mean (fixed (V := fun _ => Out) H c) fun r => ind (W r) := by
  rw [Env.ofReal_pr, Env.law_map, Env.law_fixed, ← mean_ind_true, mean_map]
end General

variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- The keys that the coordinator has tested. -/
def tested (L : X.Log) : List (Try X) := L.filterMap fun | .inl (.inr (.late (.tag v i j k))) => some (v, i, j, k) | _ => none
theorem length_tested (L : X.Log) : (tested L).length ≤ L.countP Counted := by
  rw [tested, List.length_filterMap_eq_countP]
  refine List.countP_mono_left fun x _ h => ?_
  split at h
  · rfl
  · simp at h
/-- The value of a test on a key. -/
def Hits (g : X.Fixed) (s : X.State) (y : Try X) : Prop :=
  y.2.2.1 ∉ C' ∧ y.2.2.2.Right C' (s.2.1.desk.setting []) (g.secrets y.1.list) y.1 y.2.1 y.2.2.1
/-- The key must be shut. -/
def Shut (s : X.State) (y : Try X) : Prop := y.1 ∈ s.2.1.desk.book.called y.2.2.1 ∧ y.1.steps ≠ [] ∧ Released y.1 y.2.1 ∧
  ¬ Shows C key s.2.2 y.1 (((s.2.1.seen y.2.2.1 y.1.list.coin).map (·.chals)).getD []) s.2.1.desk.book y.2.1 y.2.2.1 y.2.2.2
theorem mem_secrets {g : X.Fixed} {v : View p} {t} (h : t ∈ (fixed (fun z => g (.inl z)) (secrets (X := X) v)).support) : t = g.secrets v.list := by
  simp only [secrets, fixed_lift, secretsOf, look, mem_fixed_bind, mem_fixed_pure, mem_fixed_call, mem_fixed_each] at h
  obtain ⟨a, rfl, b, hb, rfl⟩ := h
  exact Prod.ext rfl (funext hb)
/-- All tests, one after the other. -/
def probes (l : List (Try X)) : X.Player (List (Try X × Prop)) := l.mapM fun g => (fun t : Prop => (g, t)) <$>
  call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inr (.late (.probe g.1 g.2.1 g.2.2.1 g.2.2.2)))
theorem mem_probe {g : X.Fixed} {s : X.State} {y : Try X} {r}
    (h : r ∈ (fixed g (host C C' Q key (.inr (.late (.probe y.1 y.2.1 y.2.2.1 y.2.2.2))) s)).support) : r = (Hits C' g s y, s) := by
  obtain ⟨F, W, V⟩ := s
  simp only [Firm.host, Firm.move, Firm.step, mem_fixed_map, fixed_lift] at h
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := h
  rw [mem_secrets ht]; rfl
theorem mem_probes {g : X.Fixed} {s : X.State} {l : List (Try X)} {r}
    (h : r ∈ (fixed g ((probes l).serve (host C C' Q key) s)).support) : r = (l.map fun y => (y, Hits C' g s y), s) := by
  induction l generalizing r with
  | nil => exact mem_fixed_pure.1 h
  | cons y l ih =>
    simp only [probes, List.mapM_cons, serve_seq, serve_map, serve_call, serve_pure, mem_fixed_bind, mem_fixed_map, mem_fixed_pure] at h
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := h
    obtain rfl := mem_probe C C' Q key ha
    obtain rfl := ih hb
    rfl
/-- If the test on the record holds, a tested key hits and must be shut. -/
theorem of_luck {g : X.Fixed} {L : X.Log} {s : X.State} {t : Prop} (h : t ∈ (fixed g (keyLuck C C' key L s)).support) (ht : t) :
    ∃ y ∈ tested L, Hits C' g s y ∧ Shut C key s y := by
  simp only [keyLuck, anyOf, mem_fixed_map, mem_fixed_mapM] at h
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨x, hx, tx⟩ := ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < L.length := hl.length_eq ▸ hi
  have e := hl.get hi' hi
  have m : L.get ⟨i, hi'⟩ ∈ L := List.get_mem _ _
  generalize L.get ⟨i, hi'⟩ = z at e m
  change l[i] ∈ _ at e
  generalize l[i] = u at e tx
  split at e
  next v i j k =>
    simp only [fixed_lift, mem_fixed_bind, mem_fixed_pure] at e
    obtain ⟨t, ht, rfl⟩ := e
    rw [mem_secrets ht] at tx
    exact ⟨(v, i, j, k), List.mem_filterMap.2 ⟨_, m, rfl⟩, tx.1, tx.2⟩
  next => exact ((mem_fixed_pure.1 e) ▸ tx).elim
/-- The win in the game on shut keys. -/
def Wins (r : List (Try X × Prop) × X.State) : Prop := ∃ y ∈ r.1, y.2 ∧ Shut C key r.2 y.1
theorem guessed_eq (ν : Shares → PMF Pair) (A : X.Player (List (Try X))) :
    guessed C key C' Q ν A = Wins C key <$> closed ν (played C C' Q key (A >>= probes)) := rfl
end Keys
open Keys

theorem rareKey_of (hk : KeysShut) (hl : Logged) : Sound.RareKey := by
  intro p X C C' Z Q ε H ν key next n h h' m fine calls
  let A : X.Player (List (Try X)) := (fun r => (tested r.2.2).take h') <$> noted C Z Q next n
  have b := hk p X C C' Q ε ν key A H h h' m h' fine ⟨calls_map _ calls.1, calls_map _ calls.2.1, calls_map _ calls.2.2⟩
    (leaves_map (P := fun l : List (Try X) => l.length ≤ h') _ (fun _ => List.length_take_le _ _) _)
  have b' : mean (fixed (V := fun _ => Out) H (closed ν (played C C' Q key (A >>= probes)))) (fun r => ind (Wins C key r)) ≤
      .ofReal ((6 * h' + 34 * m) * ε) := by
    rw [guessed_eq] at b
    refine (pr_map H _ _).ge.trans ((ENNReal.ofReal_le_ofReal b).trans (le_of_eq ?_))
    congr 1; ring
  refine le_trans ?_ b'
  rw [chance, ← mean_ind_true, flat, flat]
  refine lazy_le_of_fixed _ _ _ _ _ fun g => ?_
  have e : played C C' Q key (A >>= probes) = played C C' Q key (noted C Z Q next n) >>= fun r =>
      (probes ((tested r.1.2.2).take h')).serve (host C C' Q key) r.2 := by
    simp only [played_eq, A, serve_seq, serve_map, bind_map_left]
  rw [e, fixed_bind, fixed_bind, mean_bind, mean_bind]
  refine mean_mono _ fun r hr => ?_
  have c : (tested r.1.2.2).length ≤ h' := (length_tested _).trans
    (hl p X C C' Z Q key next n h h' m (cellLaw H ν) (fun _ => True) g calls (r, fun _ => none)
      (by rw [all_fixed, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩)).2.1
  rw [List.take_of_length_le c]
  refine mean_le _ fun t ht => le_mean _ fun u hu => ind_mono fun tt => ?_
  obtain ⟨y, hy, a, a'⟩ := of_luck C C' key (L := r.1.2.2) (s := r.2) ht tt
  obtain rfl := mem_probes C C' Q key hu
  exact ⟨(y, _), List.mem_map.2 ⟨y, hy, rfl⟩, a, a'⟩

end RobustTables.Luck
