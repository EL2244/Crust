import MoulinHelped.Sealed.Keys.Witness
import MoulinHelped.Sealed.Witness.Controls
import MoulinHelped.Witness.Runs.Plan
/-! # Room in the caps, and the control on a changed ciphertext -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Witness (trio)
variable {G : Setup} {α β : Type} {o : (z : Oracle G) → Oracle.Ans G z}

/-- Two committees of 128 machines at threshold 2. -/
def wider : Setup := ⟨256, 2 ^ 64, 1, 2 ^ 64, 1, 2 ^ 64, ∅, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem wider_ok : wider.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by decide)⟩, fun ρ => ⟨fun a ha b hb h => ?_, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  · have ha' : a.val / 128 = ρ := (mem_filter.1 ha).2
    have hb' : b.val / 128 = ρ := (mem_filter.1 hb).2
    have : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1
    omega
  · by_cases h : ρ < 2
    · refine .inr ⟨⟨le_rfl, Nat.lt_succ_self 1⟩, ?_, rfl⟩
      let f (k : Fin 3) : Party wider := ⟨128 * ρ + k, by show _ < 256; omega⟩
      have : #(univ.image f) = 3 := by
        rw [card_image_of_injective _ fun a b e => Fin.ext (by have := congrArg Fin.val e; simp only [f] at this; omega)]; rfl
      exact this.ge.trans (card_le_card fun j m => by
        obtain ⟨k, -, rfl⟩ := mem_image.1 m
        exact mem_filter.2 ⟨mem_univ _, by show (128 * ρ + k) / 128 = ρ; omega⟩)
    · refine .inl (eq_empty_of_forall_notMem fun j hj => h ?_)
      have : j.val / 128 = ρ := (mem_filter.1 hj).2
      have : j.val < 256 := j.2
      omega
set_option exponentiation.threshold 1024 in
theorem roomy : Roomy := by
  refine ⟨wider, rfl, ⟨wider_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by decide, by decide, ?_⟩
  unfold addedTerm own secrets
  dsimp only [Gains.counted, wider]
  norm_num

/-- At the table o the result meets P, whatever the KEM answers. -/
def Sure (o : (z : Oracle G) → Oracle.Ans G z) (P : α → Prop) : Real G α → Prop
  | .ret a => P a
  | .draw q k => ∀ b ∈ q.support, Sure o P (k b)
  | .ask (.inl z) k => Sure o P (k (o z))
  | .ask (.inr _) k => ∀ y, Sure o P (k y)
variable {P : α → Prop} {P' : β → Prop}
theorem Sure.bind {p : Real G α} {f : α → Real G β} (h : Sure o P p) (h' : ∀ a, P a → Sure o P' (f a)) : Sure o P' (p >>= f) := by
  show Sure o P' (p.bind f)
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => cases x; exacts [ih _ h, fun y => ih y (h y)]
theorem sure_lift (p : Prog (Sealed.Oracle G) (Sealed.Oracle.Ans G) α) (h : ∀ a ∈ (fixed (fun z => o (.inl z)) p).support, P a) :
    Sure o P (p.via fun z => (.ask (.inl (.inl z)) .ret : Real G _)) := by
  induction p with
  | ret a => exact h a ((PMF.mem_support_pure_iff ..).2 rfl)
  | draw q k ih => exact fun b m => ih b fun a u => h a ((PMF.mem_support_bind_iff ..).2 ⟨b, m, u⟩)
  | ask x k ih => exact ih _ h
theorem Sure.holds {W : Wire G} {i} {p : Real G α} (h : Sure o P p) (z : Vault G) :
    ∀ y ∈ (fixed o (p.serve ((layered W).link (fun _ => False) i) z)).support, P y.1 := by
  induction p generalizing z with
  | ret a => intro y m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro y m; obtain ⟨b, u, v⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b u) z y v
  | ask x k ih =>
    cases x with
    | inl x => exact ih _ h z
    | inr x =>
      intro y m
      have m' : y ∈ (fixed o ((layered W).link (fun _ => False) i (.inr x) z >>= fun r => (k r.1).serve ((layered W).link (fun _ => False) i) r.2)).support := m
      rw [fixed_bind] at m'
      obtain ⟨r, -, v⟩ := (PMF.mem_support_bind_iff ..).1 m'
      exact ih _ (h _) _ y v
/-- A half reads the first byte of the higher ciphertext, and a view tag the first byte of its key. -/
def telling : (z : Oracle G) → Oracle.Ans G z
  | .inr (.half _ a b h) => fun _ => if a < b then h.2.2 0 else 0
  | .inl (.inr (.keyed k (.mark ..))) => fun _ => k 0
  | z => (Oracle.law G z).support_nonempty.some
theorem sure_key {i j : Party G} (ne : i ≠ j) (s) (h : Handle G) : Sure telling (· = fun _ => h.2.2 0) (keyOf i s j (some h)) := fun _ _ => funext fun k => by
  show (if i < j then h.2.2 0 else 0) ^^^ (if j < i then h.2.2 0 else 0) = h.2.2 0
  have (a : Fin 256) : a ^^^ 0 = a ∧ 0 ^^^ a = a := by revert a; decide +kernel
  rcases lt_or_gt_of_ne ne with u | u
  · rw [if_pos u, if_neg u.not_gt]; exact (this _).1
  · rw [if_neg u.not_gt, if_pos u]; exact (this _).2
theorem sure_old {i j : Party G} (ne : i ≠ j) (h : Handle G) {x : Want G} (e : peers i x = [j]) {P : x.Ans → Prop}
    (u : ∀ keys, keys j = (fun _ => h.2.2 0) → ∀ a ∈ (fixed (fun z => telling (.inl z)) (x.real i keys 0)).support, P a) :
    Sure telling P ((wish (.old (fun _ => some h) x)).via (Wish.real i 0 0)) := by
  refine Sure.bind (P := P) ?_ fun _ v => v
  rw [Wish.real, e, List.mapM_cons]
  refine Sure.bind (P := (· = [(j, fun _ => h.2.2 0)])) (Sure.bind (P := (· = (j, fun _ => h.2.2 0))) ((sure_key ne _ h).bind fun _ v => congrArg (j, ·) v) fun _ v =>
    congrArg (· :: []) v) fun l v => sure_lift _ (u _ (by simp [v]))
theorem mates_ne {i j : Party G} {t : Task G} (m : j ∈ mates i t) : j ≠ i := by
  cases t with
  | keygen => exact (mem_erase.1 m).1
  | batch => exact (notMem_empty _ m).elim
  | reshare S key ρ =>
    unfold mates at m; dsimp only at m; split_ifs at m with u
    exacts [(mem_erase.1 m).1, fun e => u (e ▸ m)]
theorem changed : Changed := by
  refine ⟨?_, ?_, fun G g a i nonces cts list y m z mz lv => ?_⟩
  · let i : Party (trio 1) := ⟨0, by decide⟩; let j : Party (trio 1) := ⟨1, by decide⟩
    have ne : i ≠ j := by decide
    have oi : others {i, j} i = [j] := by rw [others, erase_insert (by simpa using ne), sort_singleton]
    have oj : others {i, j} j = [i] := by rw [others, pair_comm, erase_insert (by simpa using ne.symm), sort_singleton]
    have differ : ((.keygen 0, 0, 0) : Handle (trio 1)) ≠ (.keygen 0, 0, 1) := fun e => absurd (congrFun (congrArg (·.2.2) e) 0) (by decide)
    refine ⟨trio 1, ⟨fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ => by decide⟩, telling, { knows := [(some i, j, 0), (some j, i, 0), (some j, i, 1)] }, i, j,
      (.keygen 0, 0, 0), (.keygen 0, 0, 1), 0, ne, rfl, fun e => absurd (congrFun e 0) (by decide), fun x m => ?_, rfl, fun x m y my y' my' => ?_⟩
    · rcases List.mem_pair.1 m with rfl | rfl
      exacts [⟨.head _, .tail _ (.head _)⟩, ⟨.head _, .tail _ (.tail _ (.head _))⟩]
    have a : y.1.1 = [0] := (sure_old ne.symm (.keygen 0, 0, 0) (x := .close .view 0 {i, j} false []) oj (P := fun y : Closed => y.1 = [0]) fun keys e a u => by
      rw [fixed_close, oj] at u
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact congrArg (fun m : Mark => [m]) (funext fun _ => congrFun e 0)).holds _ y my
    refine (sure_old ne x (x := .due 0 {i, j} (total y.1.1)) oi (P := fun b : Bool => b = decide (x = (.keygen 0, 0, 0))) fun keys e b u => ?_).holds _ y' my'
    rw [Want.real, fixed_map, oi, fixed_marks keys .view (fun j => j) (fun _ => i), PMF.pure_map] at u
    obtain rfl := (PMF.mem_support_pure_iff ..).1 u
    have t : total ([j].map fun j => telling (G := trio 1) (.inl (.inr (.keyed (keys j) (.mark .view j i 0))))) = total [fun _ => x.2.2 0] :=
      congrArg (fun m => total [m]) (funext fun _ => congrFun e 0)
    rw [a]
    refine (congrArg (fun m => decide (total [0] = m)) t).trans (decide_eq_decide.2 ?_)
    rcases List.mem_pair.1 m with rfl | rfl
    · exact iff_of_true rfl rfl
    · exact iff_of_false (fun e => absurd (congrFun e 0) (by decide)) differ.symm
  · intro G W g a i r handed tags sum list deep no
    have h (x) : fixed g (old a.ring (want (.hash x))) = .pure (g (.old a.ring (.hash x))) := rfl
    have d : fixed g a.drop = .pure (some (.nothing, { a with proc.live := false }, none)) := rfl
    have u : fixed g (sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th (tagging a.proc.t a.proc.depth) y)) : Acts G Bool) = .pure false := by
      cases sum with
      | none => rfl
      | some y => exact congrArg PMF.pure (no y rfl)
    rw [Seat.reply, fixed_bind, h, PMF.pure_bind]
    split_ifs
    · exact d
    all_goals
      rw [fixed_bind, u, PMF.pure_bind]
      beta_reduce
      rw [if_pos Bool.false_ne_true]; exact d
  · rw [Seat.greet, fixed_bind] at m
    obtain ⟨_, own, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 own
    split_ifs at m with u
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
      cases mz; cases lv
    simp only [fixed_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨_, -, _, view, _, -, m⟩ := m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    cases mz
    refine ⟨not_not.1 fun v => u (.inl v), (PMF.mem_support_pure_iff ..).1 view, fun j mj => ⟨_, if_pos mj, ?_⟩⟩
    rcases lt_or_gt_of_ne (mates_ne mj) with u | u <;> simp [Handle.from, u, u.not_gt]
end MoulinHelped.Sealed.Keys
