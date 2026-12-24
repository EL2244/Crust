import Graupel.Moves.Proof.RareFreshBase
/-! # Repeated nonces and stored keys that are zero -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Fresh
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {κ : Pairs L kem} {Q : ℕ} {ρ : Room L} {g : Table L kem}
  {v : Vault L kem} {l : List (Mark L kem.CT)} {s : Seat L} {x : Door L kem} {e : Mark L kem.CT} {h : Label L kem.CT}

theorem mem_warned (m : e ∈ warned l v x) : e = .odd ∨ ∃ s r me k tid d, e = .aimed s r me k tid d := by
  cases x <;> simp only [warned, List.not_mem_nil, List.mem_append] at m
  rcases m with m | m
  · split at m <;> simp at m; exact .inr ⟨_, _, _, _, _, _, m⟩
  · split at m <;> simp at m; exact .inl m
/-- A mark that is neither an event nor a warning is among those noted after the events. -/
theorem added_split {a b} (z : added F g x (v, l) = a ++ e :: b) (n : ∀ y, e ≠ .event y) (n' : e ∉ warned l v x) :
    ∃ b', noted F v (turn F g .own x v).2 x (turn F g .own x v).1 = a ++ e :: b' ∧ b = b' ++ ((news F g .own x v).map .event ++ warned l v x) := by
  rw [added, List.append_assoc] at z
  rcases List.append_eq_append_iff.1 z with ⟨c, -, i⟩ | ⟨_ | ⟨_, c⟩, j, i⟩
  iterate 2
    have : e ∈ (news F g .own x v).map .event ++ warned l v x := by first | (rw [i]; simp) | (simp only [List.nil_append] at i; rw [← i]; simp)
    rcases List.mem_append.1 this with m | m
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact absurd rfl (n y)
    · exact absurd m n'
  cases i; exact ⟨c, j, rfl⟩
theorem look_shut {u y} (a : v.label s u = some h) (o : v.Hidden h) (p : place v.Inner h y = ⟨cell h y, id⟩) : look g v s u y = g (cell h y) := by
  rw [look, peek, aim_shut a o]
  exact congrArg (fun z : At L y => z.2 (g z.1)) p
/-- From the bound at fixed ML-KEM keys and first keys to the chance. -/
theorem chance_le {P : List (Mark L kem.CT) → Prop} {B} {c : ℝ} (n : 0 ≤ c)
    (a : ∀ κ f, run Spot.law (looking (booked F)) (B (publics κ)) (start κ f, []) (fun s => ind (P s.2)) ≤ .ofReal c) :
    (viewed F fun _ l => P l).chance B ≤ c := by
  rw [← ENNReal.ofReal_le_ofReal_iff n, viewed_eq]
  exact mean_le _ fun κ _ => mean_le _ fun f _ => a κ f

/-! ## Nonces -/
/-- The name of the key for coins. -/
def coinName (v : Vault L kem) (s : Seat L) (me : Number) : Label L kem.CT :=
  if me.val < 128 then .coin s ((v.origin s).map (·.1)) else .hk s
theorem label_coin (me) : v.label s (coinAt s me) = some (coinName v s me) := by
  unfold coinAt coinName; split <;> simp [Vault.label]
theorem coin_hidden (me) (o : s ∉ v.fallen) : v.Hidden (coinName v s me) := by unfold coinName; split <;> exact ⟨o, o⟩
/-- A new nonce, with the set of all earlier ones. -/
def nonceAims (t : St L kem) : Door L kem → List (Aim L kem)
  | .key s _ (.draw me fresh .nonce view) => if Unread t.1 (coinName t.1 s me) (.draw me fresh .nonce view) then
      [⟨coinName t.1 s me, .draw me fresh .nonce view, {u | .drew u ∈ t.2}⟩] else []
  | _ => []
def drawn (l : List (Mark L kem.CT)) : List Digest := l.filterMap fun | .drew u => some u | _ => none
theorem drawn_added : (drawn (added F g x (v, l))).length ≤ (!x.asks).toNat := by
  have a : drawn ((news F g .own x v).map Mark.event) = [] := by simp [drawn]
  have b : drawn (warned l v x) = [] := List.filterMap_eq_nil_iff.2 fun e m => by
    rcases mem_warned m with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl
  have c : (drawn (noted F v (turn F g .own x v).2 x (turn F g .own x v).1)).length ≤ (!x.asks).toNat := by
    generalize turn F g .own x v = r
    obtain ⟨y, v'⟩ := r
    dsimp only
    unfold noted
    split
    iterate 2 cases v.shut _ _ <;> exact Nat.zero_le _
    all_goals first | (split <;> simp [drawn]; done) | simp [drawn, Door.asks]
  simp only [drawn, added, List.filterMap_append] at a b c ⊢
  rw [a, b, List.append_nil, List.append_nil]; exact c
theorem nonce_cover (a : Sane κ Q ρ (v, l)) (o : ρ.Lets x) (p : Leads (added F g x (v, l) ++ l) Repeated) :
    Leads l Repeated ∨ ∃ b ∈ nonceAims (v, l) x, g (cell b.1 b.2.1) ∈ b.2.2 := by
  refine (ever_append.1 p).imp id fun ⟨c, e, b, z, ⟨u, i, m⟩, calm⟩ => ?_
  subst i
  obtain ⟨b', z', rfl⟩ := added_split z nofun fun m => by rcases mem_warned m with i | ⟨_, _, _, _, _, _, i⟩ <;> cases i
  clear z; rename' z' => z
  have i : .drew u ∈ noted F v (turn F g .own x v).2 x (turn F g .own x v).1 := by rw [z]; simp
  obtain ⟨s, ek, me, fresh, view, rfl⟩ : ∃ s ek me fresh view, x = .key s ek (.draw me fresh .nonce view) := by
    generalize turn F g .own x v = r at i
    obtain ⟨y, v'⟩ := r
    dsimp only at i
    unfold noted at i
    split at i <;> first | exact ⟨_, _, _, _, _, rfl⟩ | (exfalso; revert i; (try split) <;> simp)
  have hid := coin_hidden me (mt (a.fallen s).1 o.1)
  have sh := marks_shut (k := keyAt (v.ring s) (coinAt s me)) (x := .draw me fresh .nonce view) (label_coin me) hid id
  obtain ⟨rfl, rfl⟩ : u = look g v s (coinAt s me) (.draw me fresh .nonce view) ∧ b' = [] := by
    rcases c with _ | ⟨_, c⟩
    · cases z; exact ⟨rfl, rfl⟩
    · cases c <;> cases z
  simp only [news, logged, trace, sh, List.nil_append, List.map_cons, List.map_nil, List.cons_append] at m calm
  have u : Unread v (coinName v s me) (.draw me fresh .nonce view) := ⟨hid, fun k i => calm.head (.inr (.inr ⟨_, _, _, .inl ⟨rfl, rfl, rfl⟩, by
    have j := List.mem_append_right (warned l v (.key s ek (.draw me fresh .nonce view))) (a.mem.2 i)
    by_cases n : k = keyAt (v.ring s) (coinAt s me)
    · exact .inr (.inr (.inr (.inr (.inl ⟨trivial, _, j, .inl ⟨rfl, n, rfl⟩⟩))))
    · exact .inr (.inr (.inl ⟨k, n, _, _, j, .inl ⟨rfl, rfl, rfl⟩⟩))⟩))⟩
  refine ⟨_, by rw [nonceAims, if_pos u]; exact List.mem_singleton_self _, ?_⟩
  rw [look_shut (label_coin me) hid (by cases coinName v s me <;> rfl)] at m
  rcases List.mem_cons.1 m with m | m; · cases m
  exact (List.mem_append.1 m).resolve_left fun m => by rcases mem_warned m with i | ⟨_, _, _, _, _, _, i⟩ <;> cases i
theorem drawn_weight {m : ℕ} (j : (drawn l).length ≤ m) : mean (unif Digest) (fun a => ind (a ∈ {u : Digest | .drew u ∈ l})) ≤ m / 2 ^ 512 := by
  rw [← card_Dig]
  refine mean_unif_set _ m ?_
  refine (Set.encard_le_encard (t := (drawn l).toFinset) fun u i => ?_).trans ?_
  · exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, i, rfl⟩)
  · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans j
theorem _root_.Graupel.Reshare.Moves.Rare.nonces_share : Share Repeated fun _ _ _ _ m _ => m ^ 2 / 2 ^ 512 :=
    fun E L kem F B δ γ q m n o _ _ => chance_le (by positivity) fun κ f => by
  refine (fresh_le (aims := nonceAims) (κ := κ) (fun ρ s x _ _ b i => ?_) (Leads · Repeated) (m / 2 ^ 512) (fun _ ρ s => (drawn s.2).length + ρ.m ≤ m)
    (fun g ρ s x _ j o => ?_) (fun g ρ s x a _ o => nonce_cover a o) (fun g ρ s x _ j o => ?_) (o _) (.start κ f q m n)
    (fun _ => by simp [drawn, Room.first]) ever_nil).trans_eq ?_
  · unfold nonceAims at i
    split at i
    · split at i <;> simp only [List.mem_singleton, List.not_mem_nil] at i; subst i; exact ⟨id, ‹_›⟩
    · cases i
  · have : (drawn (added F g x s)).length ≤ _ := drawn_added (v := s.1) (l := s.2)
    have := o.2.2.1
    show (drawn (added F g x s ++ s.2)).length + (ρ.m - (!x.asks).toNat) ≤ m
    rw [drawn, List.filterMap_append, List.length_append, ← drawn, ← drawn]
    omega
  · unfold nonceAims
    split
    · split
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Door.asks, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
        exact drawn_weight (le_self_add.trans j)
      · exact zero_le
    · exact zero_le
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, Room.first, sq, mul_div_assoc]

/-! ## Stored keys -/
/-- Each stored key that is read for the first time under a hidden name, with the value 0. -/
def zeroAims (t : St L kem) : Door L kem → List (Aim L kem)
  | .key s _ (.keep r rid ..) => (List.finRange 128).filterMap fun j => (t.1.link s r (newNo j)).bind fun h =>
      if Unread t.1 h (.stored rid (min s.2 j) (max s.2 j)) then some ⟨h, .stored rid (min s.2 j) (max s.2 j), {0}⟩ else none
  | _ => []
/-- A stored key that was read under a hidden name and is zero has left its mark. -/
def Marked (g : Table L kem) (t : St L kem) : Prop :=
  ∀ h k rid i j, .used h k (.stored rid i j) true ∈ t.1.log → g (cell h (.stored rid i j)) = (0 : Key) → .zero ∈ t.2
theorem held_eq {ek r rid handle share N j} (n : j ≠ s.2) (a : v.link s r (newNo j) = some h) (o : v.Hidden h) :
    ((turn F g .own (.key s ek (.keep r rid handle share N)) v).2.ring s).held j = g (cell h (.stored rid (min s.2 j) (max s.2 j))) := by
  simp only [turn, Vault.after, Vault.note, update_self, ringed, update_of_ne n, pairs, if_neg n]
  exact look_shut (u := .made r (newNo j)) a o (by cases h <;> rfl)
theorem Marked.step (a : Marked g (v, l)) : Marked g (step F g x (v, l)).2 := fun h k rid i j m z => by
  rcases List.mem_append.1 (step_log ▸ m) with m | m
  swap; · exact List.mem_append_right _ (a h k rid i j m z)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · rcases List.mem_append.1 (news_key .. ▸ m) with m | m
    · cases x <;> simp [closing] at m
    obtain ⟨⟨y, _, _⟩, i', m⟩ := List.mem_flatMap.1 m
    obtain ⟨m, -⟩ | ⟨h', u, ⟨m, o, -⟩ | ⟨m, -⟩⟩ := mem_marks m <;> cases m
    cases x <;> simp only [reads, readAt, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at i'
    case link => revert i'; cases (v.ring s).sent _ _ <;> simp [half]
    case keep r rid' handle share N =>
      obtain i' | ⟨j', n, i'⟩ := i' <;> cases i'
      have n : j' ≠ s.2 := by simpa using n
      refine List.mem_cons_of_mem _ ?_
      rw [if_pos ⟨j', n, by simp [Vault.shut, show Vault.label v s _ = _ from u, show v.Hidden h from o], (held_eq n u o).trans z⟩]
      exact List.mem_singleton_self _
    all_goals cases i'
  · simp [news] at m
  · simp only [news] at m; revert m; cases v.origin _ <;> simp
  all_goals cases m
theorem zero_cover (a : Sane κ Q ρ (v, l)) (j : Marked g (v, l)) (p : Leads (added F g x (v, l) ++ l) fun _ => Zero) :
    Leads l (fun _ => Zero) ∨ ∃ b ∈ zeroAims (v, l) x, g (cell b.1 b.2.1) ∈ b.2.2 := by
  refine (ever_append.1 p).imp id fun ⟨c, e, b, z, i, calm⟩ => ?_
  subst i
  obtain ⟨b', z', rfl⟩ := added_split z nofun fun m => by rcases mem_warned m with i | ⟨_, _, _, _, _, _, i⟩ <;> cases i
  clear z; rename' z' => z
  have i : .zero ∈ noted F v (turn F g .own x v).2 x (turn F g .own x v).1 := by rw [z]; simp
  obtain ⟨s, ek, r, rid, handle, share, N, rfl⟩ : ∃ s ek r rid handle share N, x = .key s ek (.keep r rid handle share N) := by
    generalize turn F g .own x v = r at i
    obtain ⟨y, v'⟩ := r
    dsimp only at i
    unfold noted at i
    split at i <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | (exfalso; revert i; (try split) <;> simp)
  simp only [noted, List.mem_cons, reduceCtorEq, false_or] at i
  split at i
  swap; · cases i
  obtain ⟨k, n, u, y⟩ := ‹∃ _, _›
  obtain ⟨h, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨u, o⟩ := Option.filter_eq_some_iff.1 u
  rw [held_eq n u (of_decide_eq_true o)] at y
  refine ⟨⟨h, .stored rid (min s.2 k) (max s.2 k), {0}⟩, List.mem_filterMap.2 ⟨k, List.mem_finRange k, ?_⟩, y⟩
  have new : Unread v h (.stored rid (min s.2 k) (max s.2 k)) := ⟨of_decide_eq_true o, fun k' m =>
    calm.nonzero (List.mem_append_right _ (j h k' _ _ _ m y))⟩
  rw [show v.link s r (newNo k) = some h from u, Option.bind_some, if_pos new]
theorem card_Key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card Key = 256 ^ 32 := by simp [Key]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem _root_.Graupel.Reshare.Moves.Rare.zeros_share : Share (fun _ => Zero) fun _ _ _ _ m _ => 128 * m / 2 ^ 256 :=
    fun E L kem F B δ γ q m n o _ _ => chance_le (by positivity) fun κ f => by
  have spec {s : St L kem} {x b} (i : b ∈ zeroAims s x) : ∃ h rid i j, b = ⟨h, .stored rid i j, {0}⟩ ∧ Unread s.1 h (.stored rid i j) := by
    unfold zeroAims at i
    split at i
    · obtain ⟨j, -, i⟩ := List.mem_filterMap.1 i
      obtain ⟨h, -, i⟩ := Option.bind_eq_some_iff.1 i
      split at i <;> cases i; exact ⟨_, _, _, _, rfl, ‹_›⟩
    · cases i
  refine (fresh_le (aims := zeroAims) (κ := κ) (fun ρ s x _ _ b i => ?_) (Leads · fun _ => Zero) (128 / 2 ^ 256) (fun g _ s => Marked g s)
    (fun g ρ s x _ j _ => j.step) (fun g ρ s x a j _ => zero_cover a j) (fun g ρ s x _ j o => ?_) (o _) (.start κ f q m n)
    (fun _ => nofun) ever_nil).trans_eq ?_
  · obtain ⟨_, _, _, _, rfl, u⟩ := spec i; exact ⟨id, u⟩
  · refine (List.sum_le_card_nsmul _ (1 / 2 ^ 256) fun w i => ?_).trans ?_
    · obtain ⟨b, i', rfl⟩ := List.mem_map.1 i
      obtain ⟨_, _, _, _, rfl, -⟩ := spec i'
      exact (mean_unif_set ({0} : Set Key) 1 (by simp)).trans_eq (by rw [card_Key, Nat.cast_one])
    · rw [List.length_map, nsmul_eq_mul, mul_one_div]
      unfold zeroAims
      split
      · simp only [Door.asks, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
        exact ENNReal.div_le_div_right (by exact_mod_cast (List.length_filterMap_le ..).trans (List.length_finRange ..).le) _
      · simp
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, Room.first, mul_comm (128 : ℝ≥0∞), mul_div_assoc]
theorem _root_.Graupel.Reshare.Moves.Rare.nonces : Nonces := nonces_share.part
theorem _root_.Graupel.Reshare.Moves.Rare.zeros : Zeros := zeros_share.part
end Graupel.Reshare.Moves.Rare.Fresh
