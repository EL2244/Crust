import MoulinMajority.Sealed.Adaptive.Keys.Witness.Changed
/-! # The branch on a changed ciphertext becomes the run -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (tagsAt)
open MoulinMajority.Sealed.Keys.Seen (wishes inner)
open Shared.Games Moulin.Proof
variable {G : Setup} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K K' : Party G × Party G → Dig} {h x : Party G → Dig} {i j : Party G} {z : Both W} {m : Short} {N : ℕ}
  {g : Oracles} {T : MoulinMajority.Table (Old G)} {P : ℕ → Party G → MoulinMajority.Sessions.Memory (Old G) → Prop} {b : ℕ → Party G → MoulinMajority.Message (Old G)}
  {E : ℕ → Party G → Finset (Party G)} {u : ℕ → Party G → Option (MoulinMajority.KeyInfo × Vals)} {st : Party G → Store G} {κ : Party G → MoulinMajority.Sealed.Keys.Ring (Old G)}

/-- The rounds from depth d to the end. -/
theorem later_rounds (hW : Undoes W dec) (ch : Chosen g (upTable T) o) (co : MoulinMajority.Sealed.Keys.Seen.Course (born₀ G) 0 g T (N + 4) (fun d => d = N + 2) 0 P b E u)
    (blank : ∀ d, 1 ≤ d → d < N + 3 → ∀ j ∈ G.members 0, u d j = none) (hK : ∀ i ∈ G.members 0, ∀ j, keyAt o W i (st i) j (upRing (κ i) j) = K' (pairOf i j)) :
    ∀ k d, 1 ≤ d → d + (k + 1) = N + 4 → ∀ (z : Both W) y, Tidy (fun t r => t = born G ∧ r = 0) 0 d z → Holds 0 st (fun _ => []) z → Now o 0 K' dec 0 (born₀ G) d (P d) 0 κ (b d) (E d) z y →
    ∃ y' z', runs o ((List.range' (d + 1) (k + 1)).foldlM (fun x n => turn W dec N n x) y) z = (y', z') ∧ Tidy (fun t r => t = born G ∧ r = 0) 0 (N + 4) z' ∧ Calmly z z' ∧
      Holds 0 st (fun i => if i ∈ G.members 0 then recorded (κ i) (u (N + 3) i) else []) z' := by
  intro k
  induction k with
  | _ =>
    intro d pos e z y t hs now
    obtain ⟨y', z', r, t', cm, hs', now'⟩ := round_runs (P' := P (d + 1)) (u := u d) hW MoulinMajority.Sealed.Keys.Seen.not_batch ⟨rfl, rfl⟩ (tag_born _) (tag_born _)
      (MoulinMajority.Sealed.Keys.Seen.not_ends · _) t hs (fun i m => hK i (everyone_born ▸ m)) now (decide (d = N + 2)) (fun _ _ _ _ _ => ch.2.2.2)
      (fun i m v p => ⟨co.waits _ _ _ p, co.step _ (funext ch.1) d pos (by omega) _ i m v p⟩) (co.out _)
    have r' : runs o (turn W dec N (d + 1) y) z = (y', z') := by
      rw [turn, if_neg (by omega), if_neg (by omega), ← (by simp : decide (d = N + 2) = decide (d + 1 = N + 3))]; exact r
    rw [show everyone (born₀ G).up = _ from everyone_born] at hs'
    first
    | obtain rfl : d = N + 3 := by omega
      exact ⟨y', z', (runs_then o r').trans rfl, t', cm, hs'⟩
    | rename_i ih
      obtain ⟨y'', z'', r'', t'', cm', hs''⟩ := ih (d + 1) (by omega) (by omega) z' y' t' (fun i => by
        have := hs' i
        dsimp only at this ⊢
        rwa [show (if i ∈ G.members 0 then recorded (κ i) (u d i) else []) = [] from ite_eq_right_iff.2 fun m => by rw [blank d pos (by omega) i m]; rfl] at this) now'
      exact ⟨y'', z'', (runs_then o r').trans r'', t'', cm.trans cm', hs''⟩
theorem reply_still (z z' : Both W) (t S sp y change) : runs o (replyOn W dec t S sp y change) z' = ((runs o (replyOn W dec t S sp y change) z).1, z') := by
  unfold replyOn openAll
  rw [runs_then o (runs_each o (z := z) fun j => runs_openBy ..), runs_then o (runs_each o (z := z') fun j => runs_openBy ..),
    runs_then o (runs_each o (z := z) (v := fun i => _) fun i => rfl), runs_then o (runs_each o (z := z') (v := fun i => _) fun i => rfl)]; rfl
theorem moved_up {B : Table G} {δ} (pads : ∀ i j n, T i j (.opening n) = downTable ∅ B i j (.opening n)) (near : MoulinMajority.Sealed.Keys.Seen.Moves (born₀ G) δ (downTable ∅ B) T) :
    Moved B (upTable T) := ⟨pads, near⟩
attribute [local irreducible] MoulinMajority.Plan.party MoulinMajority.Task.plan in
theorem mended : Mended := by
  intro G hG g s B hs hb
  obtain ⟨T, N, key, c, P, b, E, u, ⟨pads, δ, near⟩, two, -, co, home, img, zero, hu⟩ :=
    MoulinMajority.Sealed.Keys.Seen.key_course (G := Old G) (tie_ok.1 hG.1) rfl hG.2.1 g hs hb (downTable ∅ B)
  refine ⟨upTable T, N, key.up, c, moved_up pads near, fun W dec o K h x m i mi j mj => ?_⟩
  intro e hW ch ok he
  have ji := ne_of_mem_erase mj
  have mj₀ := mem_of_mem_erase mj
  have mi' : i ∈ (G.members 0).erase j := mem_erase.2 ⟨ji.symm, mi⟩
  have mem {k} : k ∈ everyone (born₀ G).up ↔ k ∈ G.members 0 := by rw [show everyone (born₀ G).up = _ from everyone_born]
  let ct := changedCts o W K h x i j m
  let s₀ := laterStores o W K h x
  let y₀ := firstWords o W (born₀ G) (firstStores W K h x)
  let u₁ (k : Party G) : Dig := match (y₀ k).word with | .nonce u => u | _ => 0
  let a : MoulinMajority.Sealed.Keys.Seat (Old G) := ⟨{ t := born₀ G, source := (0, 0), nonce := u₁ j }, fun _ => none, 0, update (sentTo (born G) y₀ · j) i e.1⟩
  let st := update s₀ j ((s₀ j).1, { (s₀ j).2 with made := ((i, e.1), e.2) :: (s₀ j).2.made })
  let κ := update (fun k => names o W K h x (ct k) k) j (ringAfter a j (ct j))
  have sd (k) : (s₀ k).2.seed = x k := by simp only [s₀, laterStores, startedAll]; split_ifs <;> rfl
  -- the ciphertext from k to l and its secret, as both ends now hold them
  let y (k l : Party G) : Ct × Short := if k = j ∧ l = i then e else made W o h x k l
  have dy (k l) : decaps W (x l) (y k l).1 = (y k l).2 := by
    simp only [y]; split_ifs with v
    exacts [v.2 ▸ he, ok k l]
  have key₁ (k) (mk : k ∈ G.members 0) (l) : keyAt o W k (st k) l (upRing (κ k) l) = if l ∈ (G.members 0).erase k then let n := named k l (y k l).1 (y l k).1
      joined (o (.inr (.half (List.ofFn (y k l).2) (W.input k l n)))) (o (.inr (.half (List.ofFn (y l k).2) (W.input l k n)))) else K (pairOf k l) := by
    have cy (ml : l ∈ (G.members 0).erase k) : ct k l = (y l k).1 := by
      simp only [ct, changedCts, y, and_comm (a := k = i)]; split_ifs
      exacts [rfl, true_ct mk ml]
    by_cases v : k = j
    · subst v
      have rg : upRing (ringAfter a k (ct k)) l = if l ∈ (G.members 0).erase k then some (named k l (y k l).1 (ct k l)) else none := by
        unfold upRing ringAfter
        refine (apply_ite (Option.map upHandle) ..).trans (ite_congr rfl (fun w => congrArg some ?_) fun _ => rfl)
        rw [show a.sent l = (y k l).1 by
          simp only [a, y, true_and, update_apply]; split_ifs
          exacts [rfl, true_ct (mem_of_mem_erase w) (mem_erase.2 ⟨(ne_of_mem_erase w).symm, mk⟩)]]
        exact apply_ite upHandle ..
      simp only [st, κ, update_self, rg]
      split_ifs with w
      swap; · exact spare_key
      have ne := ne_of_mem_erase w
      rw [key_some ne, (from_named ne ..).1, (from_named ne ..).2, cy w, sd, dy]
      suffices (((i, e.1), e.2) :: (s₀ k).2.made).lookup (l, (y k l).1) = some (y k l).2 by rw [this]; rfl
      by_cases q : l = i
      · subst q
        rw [show y k l = e from if_pos ⟨rfl, rfl⟩]; exact List.lookup_cons_self
      · rw [List.lookup_cons, beq_false_of_ne fun v => q (congrArg Prod.fst v)]
        simp only [y, q, and_false, if_false, s₀, laterStores, startedAll, if_pos (mem.2 mk)]
        exact look_made (fun l => made W o h x k l) ((mem_sort (· ≤ ·)).2 w)
    · simp only [st, κ, update_of_ne v, names_up]
      split_ifs with w
      swap; · exact spare_key
      rw [key_named mk w, cy w, dy, show y k l = made W o h x k l from if_neg fun q => v q.1]
  obtain ⟨K', hK'⟩ := shared_keys (f := fun k l => if k ∈ G.members 0 ∧ l ∈ (G.members 0).erase k then let n := named k l (y k l).1 (y l k).1
      joined (o (.inr (.half (List.ofFn (y k l).2) (W.input k l n)))) (o (.inr (.half (List.ofFn (y l k).2) (W.input l k n)))) else K (pairOf k l)) fun k l =>
    ite_congr (by simp only [mem_erase, eq_iff_iff]; tauto) (fun v => by dsimp only; rw [named_swap (ne_of_mem_erase v.2), joined_swap]) fun _ => congrArg K (swap ..)
  have hK (k) (mk : k ∈ G.members 0) (l) : keyAt o W k (st k) l (upRing (κ k) l) = K' (pairOf k l) := by rw [key₁ k mk, ← hK']; simp only [mk, true_and]
  obtain ⟨Kj, hj⟩ := own_keys (fun l => keyAt o W j (s₀ j) l (upRing (names o W K h x (ct j) j) l)) j
  have hK₀ (k) (mk : k ∈ everyone (born₀ G).up) (l) : keyAt o W k (s₀ k) l (upRing (names o W K h x (ct k) k) l) = update (fun _ => K') j Kj k (pairOf k l) := by
    by_cases v : k = j
    · subst v; rw [update_self]; exact hj l
    · simpa only [st, κ, update_of_ne v] using hK k (mem.1 mk) l
  have flow (L k l) : wishes (oldTable o L) k (.flow l none 0 true) = T k l ∧ wishes (oldTable o L) k (.flow l none 0 false) = T l k :=
    ⟨funext fun v => (congrFun (ch.2.2.1 _ _ _ _ trivial) _).trans (congrArg (T k l) (use_down_up v)), funext fun v => (congrFun (ch.2.2.1 _ _ _ _ trivial) _).trans (congrArg (T l k) (use_down_up v))⟩
  obtain ⟨z₁, r₁, t₁, c₁, h₁, s₁⟩ := start_born (o := o) (W := W) (K := K) (h := h) (x := x) (M := fun t r => t = born G ∧ r = 0) (rid := 0) hG tidy_opening
    (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩) fun _ => rfl
  have : Nonempty (MoulinMajority.Outgoing (Old G) (MoulinMajority.PartyState (Old G))) := ⟨{}⟩
  have : Nonempty (MoulinMajority.Broadcast (Old G) → (Party G → Vals) → MoulinMajority.PreCommit (Old G) (MoulinMajority.PrepResult (Old G))) := ⟨fun _ _ => .fail⟩
  choose! K₀ ms ks e₀ e₁ p₁ b₁ using co.first
  obtain ⟨⟨th, ws⟩, z₂, r₂, t₂, c₂, h₂, now⟩ := greet_runs (K := K') (dec := dec) (t := born₀ G) (v := 0) (κ := fun _ _ => none) (T := fun _ => T) t₁ h₁ ⟨rfl, rfl⟩ (ch.2.1 _).symm
    MoulinMajority.Sealed.Keys.Seen.not_batch s₁ ct hK₀ (fun k _ l => flow _ k l) fun k v => ⟨e₀ k v, e₁ k v⟩
  let list₁ (k : Party G) : Dig := o (.inr (.cts (only (mates k (born G)) (ct k))))
  have hth : th = o (.inl (.inr (.hash (.view 0 {} (only (everyone (born G)) list₁))))) := by
    have := r₂
    unfold greeting at this
    rw [runs_then o (runs_each o (v := list₁) fun _ => rfl), runs_then o (a := 0) (z' := z₁) (by exact congrArg (fun y : Dig => (y, z₁)) (ch.2.1 _)), runs_then o (z' := z₁) rfl, runs_bind] at this
    exact (congrArg (·.1.1) this).symm
  replace now := now.mono (P' := P 1) (b' := b 1) (E' := E 1) (fun k v _ w => w ▸ p₁ k v) (funext fun k => by split_ifs with v; exacts [(b₁ k v).symm, (co.out 1 k v).1.symm])
    (funext fun k => (co.quiet k).symm)
  obtain ⟨w₀, rfl, car⟩ := now.carry
  obtain ⟨sum, list, hl, hsum, r₃⟩ := runs_reply car (born₀ G) false (fun _ v => v) z₂
  have zero' (L) (k : Party G) : (fun l : Party G => tagsAt (inner (oldTable o L)) 0 th (E 1) (b 1) l k) = 0 := funext fun l => congrFun (if_neg (co.quiet l ▸ notMem_empty _)) k
  dsimp only at hl hsum r₃
  have : Nonempty (MoulinMajority.Sessions.Memory (Old G)) := ⟨{}⟩
  have : Nonempty (MoulinMajority.Sealed.Keys.Seat (Old G)) := ⟨a⟩
  choose! a₁ ha sa pa sh ag rg using fun k c => now.seat k c (MoulinMajority.Sealed.Keys.Seen.not_ends _ _)
  have step (L k) (v : k ∈ everyone (born₀ G).up) (m) (p : P 1 k m) := co.step (oldTable o L) (funext ch.1) 1 le_rfl (by omega) th k v m p
  simp only [zero', decide_eq_false (show 1 ≠ N + 2 by omega)] at step
  have un (k) (v : k ∈ everyone (born₀ G).up) : u 1 k = none := (hu 1 le_rfl (by omega) k (mem.1 v)).trans (if_neg (by omega))
  choose! m₂ em hb₂ slim p₂ using fun k v => step (update (fun _ => K') j Kj k) k v _ (pa k v)
  obtain ⟨w, z₃, a₂, r₄, went, off, fin⟩ := answers_run (t := born₀ G) (n := 1) (q := 0) (S := everyone (born₀ G).up) (K' := update (fun _ => K') j Kj) (b := b 2) (u := fun _ => none)
    (m := m₂) (a := a₁) (r := MoulinMajority.Sealed.Keys.joint (born₀ G) (everyone (born₀ G).up) false (b 1))
    (y := fun k => tagsAt (inner (oldTable o (update (fun _ => K') j Kj k))) 0 _ (E 2) (b 2) k) hW t₂.taken t₂.armed MoulinMajority.Sealed.Keys.Seen.not_batch
    (fun k v => ⟨ha k v, sa k v, co.waits _ _ _ (pa k v), by rw [(h₂ k).1, rg k v]; exact hK₀ k v, fun _ => ch.2.2.2⟩) hl hsum (by rw [tag_born])
    fun k v => ⟨by rw [sh k v, ← un k v]; erw [zero']; exact em k v _, hb₂ k v, slim k v⟩
  simp only [recorded, Option.map_none, Option.toList_none, List.append_nil] at went
  rw [tag_born] at fin
  have t₃ := t₂.third ⟨rfl, rfl⟩ went fun k v => ⟨(fin k v).2.1.trans (by rw [ag k v]), (fin k v).2.2.1⟩
  have clean (k) : ¬ z₃.w.log.Corrupt k := fun v => nomatch (((c₁.trans (c₂.trans went.calmly)).2 k).1.1 v)
  have f := fell_one t₃.taken (clean j)
  have h₃ (k) : (z₃.held k).1 = s₀ k ∧ (z₃.held k).2.records = [] ∧ ∀ q, 0 < q → (z₃.held k).2.procs q = none := by
    rw [went.held]; split_ifs
    exacts [⟨(h₂ k).1, (h₂ k).2.1, fun q v => (update_of_ne v.ne' ..).trans ((h₂ k).2.2 q v)⟩, h₂ k]
  -- the two steps of j again
  have g₁ := greet_at (o := o) (W := W) (i := j) (s := st j) (d := { procs := update (fun _ => none) 0 (some a.up) }) (p := 0) (a := a) (u := u₁) (c := ct j) (list := list₁) (rid := 0) (th := th)
    (by simpa only [κ, update_self] using hK j mj₀) rfl rfl rfl MoulinMajority.Sealed.Keys.Seen.not_batch ⟨rfl, rfl, rfl⟩
    rfl rfl (ch.2.1 _).symm hth (flow K' j) (e₀ j (mem.2 mj₀)) (e₁ j (mem.2 mj₀))
  obtain ⟨m₃, em', hb₃, slim', p₃⟩ := step K' j (mem.2 mj₀) _ (p₁ j (mem.2 mj₀))
  obtain ⟨hs', l, hl', g₂⟩ := reply_at (o := o) (W := W) (i := j) (s := st j) (p := 0) (n := 1) (t := born₀ G) (rid := 0) (th := th) (K := K')
    (a := ⟨{ a.proc with rid := 0, th := th, first := th, memory := { batch := some (MoulinMajority.Sealed.Seen.dealt (born₀ G) T j (ms j) (ks j)) }, age := 1 }, ringAfter a j (ct j), 0, a.sent⟩)
    (d := { procs := update (update (fun _ => none) 0 (some a.up)) 0 _ }) (by simpa only [κ, update_self] using hK j mj₀) (fun _ => ch.2.2.2) rfl rfl
    MoulinMajority.Sealed.Keys.Seen.not_batch ⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩ (co.waits _ _ _ (p₁ j (mem.2 mj₀))) (list := list) (hl j) (hsum j (mem.2 mj₀)) rfl
    (by erw [zero']; exact em' _) hb₃
  rw [un j (mem.2 mj₀), tag_born, tag_born, hl' (MoulinMajority.Sealed.Keys.Seen.not_ends _ _)] at g₂
  generalize hy : stepAt W o _ j _ = y₄ at g₂
  let z₄ : Both W := ⟨update (fun _ => none) j (some y₄.2), (z₃.fell j).w⟩
  have held (k) : z₄.held k = if k = j then y₄.2 else z₃.held k := by
    split_ifs with v
    · subst v; simp [z₄, Both.held]
    · simp only [z₄, Both.held, update_of_ne v]; exact t₃.taken.stands (clean k)
  have t₄ := t₃.fell f
  have rc (k) : (z₄.held k).2.records = ((z₃.fell j).held k).2.records ∧ (z₄.held k).2.armed = [] := by
    rw [held, f.held]; split_ifs with v
    exacts [by rw [v, g₂, (h₃ j).2.1]; exact ⟨rfl, rfl⟩, ⟨rfl, t₃.armed k⟩]
  have t₅ : Tidy (fun t r => t = born G ∧ r = 0) 0 2 z₄ := ⟨fun k => by by_cases v : k = j <;> simp [z₄, f.corrupt, clean, v], fun k => (rc k).2, t₄.marks, t₄.line, t₄.mute,
    fun k v => (rc k).1 ▸ t₄.stored k v, fun k => (rc k).1 ▸ t₄.kept k⟩
  have now₄ : Now o 0 K' dec 0 (born₀ G) 2 (P 2) 0 κ (b 2) (E 2) z₄ (o (.inl (.inr (.hash (.view th (MoulinMajority.Sealed.Keys.joint (born₀ G) (everyone (born₀ G).up) false (b 1)).up
      (only (everyone (born₀ G).up) list))))), update (fun k => (w k).up) j y₄.1) := by
    refine ⟨fun k v _ => ?_, ⟨update w j (y₄.1.down ∅), funext fun k => ?_, fun k => ?_⟩, fun k v => ?_⟩
    · rw [held]; split_ifs with q
      · subst q
        rw [g₂]
        refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, ?_, two_ne_zero⟩, p₃, rfl, rfl, by simp only [κ, update_self]⟩
        exact if_pos hb₃
      · rw [went.held, if_pos v]
        exact ⟨a₂ k, rfl, (fin k v).2.2.2.2.2.2.2 (MoulinMajority.Sealed.Keys.Seen.not_ends _ _), (fin k v).2.2.2.2.2.1 ▸ p₂ k v, (fin k v).2.2.2.1.trans (sh k v),
          by rw [(fin k v).2.2.2.2.2.2.1, ag k v], ((fin k v).2.2.2.2.1.trans (rg k v)).trans (by simp only [κ, update_of_ne q]; rfl)⟩
    · dsimp only
      by_cases q : k = j
      · subst q; rw [update_self, update_self, g₂]; rfl
      · rw [update_of_ne q, update_of_ne q]
    · rw [if_neg (by decide : 2 ≠ 1)]
      split_ifs with v
      · by_cases q : k = j
        · subst q; rw [update_self, g₂]; exact ⟨_, _, _, rfl, hW.old _ _ _ ({ b 2 k with seeds := fun _ => none }, _, _) slim' rfl⟩
        · have := (fin k v).1
          rwa [update_of_ne q, ← update_of_ne q (y₄.1.down ∅) w] at this
      · have q : k ≠ j := fun q => v (q ▸ mem.2 mj₀)
        exact ⟨by rw [update_of_ne q, off k v], (co.out 2 k v).1, if_neg ((co.out 2 k v).2 ▸ notMem_empty _)⟩
    · by_cases q : k = j
      · subst q; dsimp only; rw [update_self, g₂]
      · dsimp only; rw [update_of_ne q]; simp only [MoulinMajority.Sealed.Keys.Said.up, (fin k v).2.1, ag k v]; rfl
  have h₄ : Holds 0 st (fun _ => []) z₄ := fun k => by
    rw [held]; split_ifs with v
    · subst v; rw [g₂]; exact ⟨rfl, rfl, fun q v => by simp [v.ne']⟩
    · simpa only [st, update_of_ne v] using h₃ k
  obtain ⟨y₅, z₅, r₅, t₆, cm, h₅⟩ := later_rounds hW ch co (fun d a b k v => (hu d a (by omega) k v).trans (if_neg (by omega))) hK (N + 1) 2 one_le_two (by omega) z₄ _ t₅ h₄ now₄
  have fl : fallen z₅.w.log = {j} := by ext k; simp [mem_fallen, (cm.2 k).1, z₄, f.corrupt, clean]
  have up {k} (v : k ∈ (G.members 0).erase j) : ¬ z₅.w.log.Corrupt k := fun q => ne_of_mem_erase v (mem_singleton.1 (fl ▸ mem_fallen.2 q))
  have recs {k} (v : k ∈ (G.members 0).erase j) : (z₅.held k).2.records = [(key.up, curve (G.f 0) c (G.point k), upRing fun l => if l ∈ G.members key.committee then κ k l else none)] := by
    rw [(h₅ k).2.1]; dsimp only
    rw [if_pos (mem_of_mem_erase v), hu _ (by omega) (by omega) k (mem_of_mem_erase v), if_pos rfl]; rfl
  have ends := t₆.ends hG (fl ▸ bears_one hG mj₀)
  refine ⟨z₅.w, mem_of_ran o ?_, fl, ends.1, ends.2, ?_, ⟨hs, img⟩, zero, fun k v => ⟨_, t₆.taken.stands (up v) ▸ recs v, fun q => ?_⟩⟩
  · have dir : runs o (.ask (.ideal none i) fun k => .ret (k.getD []) : Net W Bytes) z₁ = (publicKeys W x i, z₁) := by
      have : Hop.eval o ((model W).answer (.ideal none i) z₁.w) = (some (z₁.w.shared i), z₁.w) := by rw [Model.answer, if_pos nofun]; rfl
      unfold runs
      rw [show (Prog.ask (.ideal none i) fun k => .ret (k.getD []) : Net W Bytes).serve (acting W) z₁.d = .ask (.ideal none i) fun k => .ret (k.getD [], z₁.d) from rfl, ran_ask, this, c₁.1]
      rfl
    have k₁ (k) : ¬ z₁.w.log.Corrupt k := fun v => nomatch ((c₁.2 k).1.1 v)
    have k₂ (k) : ¬ z₂.w.log.Corrupt k := fun v => k₁ k ((c₂.2 k).1.1 v)
    have again := reply_still (o := o) (dec := dec) z₂ ⟨fun _ => none, (z₃.fell j).w⟩ (born G) (everyone (born G)) false (th, fun k => (w₀ k).up) fun _ v => v
    erw [r₃] at again
    have sj : (z₃.w.state j).1 = s₀ j := t₃.taken.stands (clean j) ▸ (h₃ j).1
    refine (ran_then o (ran_of_runs r₁ t₁.taken k₁)).trans ((ran_then o (ran_of_runs (plain t₁.taken k₁ ▸ dir) t₁.taken k₁)).trans
      ((ran_then o (ran_of_runs (plain t₁.taken k₁ ▸ r₂) t₂.taken k₂)).trans ((ran_then o (ran_of_runs (plain t₂.taken k₂ ▸ (runs_then o r₃).trans ((runs_then o r₄).trans
        (runs_pure o (_, _) z₃))) t₃.taken clean)).trans ((ran_then o (ran_fall o (clean j))).trans ((ran_then o (ran_each o (v := list₁) fun _ => rfl)).trans ?_)))))
    rw [ran_then o (ran_oracles ..), sj]
    rw [show st j = _ from update_self ..] at g₁ hy
    erw [show Hop.eval o (running W j _ _) = _ from g₁]
    rw [ran_then o ((runs_idle _ _ (by erw [again]; exact fun _ => nofun)).trans (by erw [again])), ran_then o (ran_oracles ..)]
    erw [show Hop.eval o (running W j _ _) = y₄ from hy]
    exact (ran_map ..).trans (congrArg (fun r : (Dig × Words G) × Both W => ((), r.2.w)) r₅)
  · obtain ⟨_, _, _, _, a, e⟩ := t₆.stored i (up mi') _ (recs mi' ▸ List.mem_singleton_self _)
    exact ⟨i, _, _, _, _, a, e⟩
  · subst q
    have := names_up (o := o) (W := W) (K := K) (h := h) (x := x) (i := k) (j := j) (ct k)
    rw [if_pos mj, show ct k j = e.1 from if_pos ⟨rfl, rfl⟩] at this
    exact (congrArg (Option.map upHandle) ((if_pos (home ▸ mj₀)).trans (congrFun (update_of_ne ji.symm ..) j))).trans this
end MoulinMajority.Adaptive.Sealed.Keys.Witness
