import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileDesk
/-! # The run that signs a key file, and the control -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing.Filing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel request)
variable {key : KeyInfo} {v : Sit → Vals} {U : Sequel} {j : Sit} {n : ℕ} {a : (x : Wish Tri) → x.Ans} {γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z} {T : Table Tri}


variable (key v U) in
/-- Each party stands at its level. -/
structure Runs (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j, Placed key v U (lvl n D j) j (c.state j).1.1.2)
  marks : ∀ i run x y l, .step i run x y l ∈ (viewed c).events → (x = .inr (.copy 0 0) ∨ x = .inl (.sign (filing key)) ∧ 20 < lvl n D i) ∧ y.trusts = none ∧
    ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tb key ∧ z.2.1 = one
  line : ∀ j, (ages (viewed c) j 0).Nodup ∧ (ages (viewed c) j one).Nodup ∧ ∀ k ∈ ages (viewed c) j one, k < ageAt (lvl n D j)
  stored : Stored (viewed c) key
  approved : ∀ j, 20 < lvl n D j → (viewed c).Started j 0 (.sign (filing key))
  sealed : ∀ j, 19 < lvl n D j → Spoke (viewed c) j (tb key) one 18 (zeros 272 ++ if j ∈ (tb key).signers then [] else MoulinHelped.pack termForm Run.help)
  first : ∀ j, 21 < lvl n D j → j ∈ (tb key).signers → Spoke (viewed c) j (tb key) one 19 (MoulinHelped.pack [(true, 1536)] (U.W 0 j).sum)
  bid : ∀ j, 21 < lvl n D j → j ∈ (tb key).signers → ∃ said, .step j 0 (.inr (.file 1 0 (reported key) [0])) said [] ∈ c.log.events ∧ said.mark = some (tb key, one, 19)
  fourth : ∀ j, 24 < lvl n D j → j ∈ (tb key).signers → Spoke (viewed c) j (tb key) one 22 (MoulinHelped.pack [(false, 1280)] (U.W 3 j).sum)
theorem Runs.step {n D c j} (h : Runs key v U n D c) (hj : j ∉ D) {y : Said Tri} {d u u'}
    (cl : Clear ⟨c.log.add (.step j 0 (moveAt key U n j) y []), update c.state j ((((0, 0), d), u), u'), c.shared⟩)
    (d₁ : Placed key v U (n + 1) j d) (d₂ : y.mark = markAt key n j) (d₀ : y.trusts = none) (d₃ : n = 19 → y.word = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else MoulinHelped.pack termForm Run.help))
    (d₄ : n = 21 → j ∈ (tb key).signers → y.word = .octets (MoulinHelped.pack [(true, 1536)] (U.W 0 j).sum))
    (d₅ : n = 24 → j ∈ (tb key).signers → y.word = .octets (MoulinHelped.pack [(false, 1280)] (U.W 3 j).sum)) :
    Runs key v U n (insert j D) ⟨c.log.add (.step j 0 (moveAt key U n j) y []), update c.state j ((((0, 0), d), u), u'), c.shared⟩ := by
  have up (i) : lvl n D i ≤ lvl n (insert j D) i := by unfold lvl; simp only [mem_insert]; split_ifs <;> first | omega | tauto
  have both (k : ℕ) (i) (v : k < lvl n (insert j D) i) : k < lvl n D i ∨ i = j ∧ n = k := by
    by_cases w : i = j
    · subst w; rw [lvl_self] at v; rw [lvl_out hj]
      exact (Nat.lt_succ_iff_lt_or_eq.1 v).imp_right fun e => ⟨rfl, e.symm⟩
    · exact .inl (lvl_other w ▸ v)
  refine ⟨cl, fun i => ?_, fun i run x z l v => ?_, fun i => ?_, ?_, fun i v => (both 20 i v).elim (fun v => ?_) fun w => ?_, fun i v => (both 19 i v).elim (fun v => ?_) fun w => ?_,
    fun i v m => (both 21 i v).elim (fun v => ?_) fun w => ?_, fun i v m => (both 21 i v).elim (fun v => ?_) fun w => ?_, fun i v m => (both 24 i v).elim (fun v => ?_) fun w => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [lvl_self, update_self]; exact d₁
    · dsimp only; rw [lvl_other v, update_of_ne v]; exact h.desk i
  · rcases List.mem_cons.1 v with v | v
    · cases v
      refine ⟨?_, d₀, fun z w => ?_⟩
      · rw [lvl_self]; unfold moveAt; split_ifs
        exacts [.inl rfl, .inr ⟨rfl, by omega⟩, .inl rfl, .inl rfl]
      · rw [d₂, markAt] at w; split_ifs at w <;> cases w
        exact .inr ⟨rfl, rfl⟩
    · exact ⟨(h.marks _ _ _ _ _ v).1.imp_right fun w => ⟨w.1, w.2.trans_le (up i)⟩, (h.marks _ _ _ _ _ v).2⟩
  · rw [viewed_step, ages_step, ages_step, d₂]
    obtain ⟨l₁, l₃, l₄⟩ := h.line i
    by_cases v : j = i
    · subst v
      rw [lvl_out hj] at l₄; rw [if_pos rfl, if_pos rfl, lvl_self, markAt]
      have mono : ageAt n ≤ ageAt (n + 1) := by unfold ageAt; split_ifs <;> omega
      split_ifs with w
      · exact ⟨l₁, l₃, fun k x => (l₄ k x).trans_le mono⟩
      · simp only [Option.filter_some, decide_true, if_true, one_ne, decide_false, Bool.false_eq_true, if_false, Option.map_some, Option.map_none, Option.toList_some,
          Option.toList_none, List.nil_append, List.singleton_append]
        have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
        exact ⟨l₁, List.nodup_cons.2 ⟨fun x => (l₄ _ x).false, l₃⟩, fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₄ k x; omega⟩
    · rw [if_neg v, if_neg v, lvl_other (Ne.symm v)]; exact ⟨l₁, l₃, l₄⟩
  · obtain ⟨k, run, x, y, l, t, t'⟩ := h.stored; exact ⟨k, run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨o, l, t⟩ := h.approved i v; exact ⟨o, l, .tail _ t⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨y, [], .head _⟩
  · obtain ⟨run, x, y, l, t, t'⟩ := h.sealed i v; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂.trans (if_neg (by omega)), d₃ rfl⟩
  · obtain ⟨run, x, y, l, t, t'⟩ := h.first i v m; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂.trans (if_neg (by simp [m])), d₄ rfl m⟩
  · obtain ⟨z, t, t'⟩ := h.bid i v m; exact ⟨z, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨y, .head _, d₂.trans (if_neg (by simp [m]))⟩
  · obtain ⟨run, x, y, l, t, t'⟩ := h.fourth i v m; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂.trans (if_neg (by simp [m])), d₅ rfl m⟩
theorem Runs.next {n c} (h : Runs key v U n univ c) : Runs key v U (n + 1) ∅ c :=
  ⟨h.clear, fun j => lvl_next n j ▸ h.desk j, fun i run x y l v => lvl_next n i ▸ h.marks i run x y l v, fun j => lvl_next n j ▸ h.line j, h.stored,
    fun j => lvl_next n j ▸ h.approved j, fun j => lvl_next n j ▸ h.sealed j, fun j => lvl_next n j ▸ h.first j, fun j => lvl_next n j ▸ h.bid j, fun j => lvl_next n j ▸ h.fourth j⟩
/-- The run starts where key generation has ended. -/
theorem runs_start {c : Board} (cl : Clear c) (desk : ∀ j, let d := (c.state j).1.1.2; d.armed = [] ∧ d.procs 1 = none ∧ ∃ ring, d.named = [(zeros 64, key, v j, ring)])
    (marks : ∀ i run x y l, .step i run x y l ∈ (viewed c).events → x = .inr (.copy 0 0) ∧ y.trusts = none ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0)
    (line : ∀ j, (ages (viewed c) j 0).Nodup) (st : Stored (viewed c) key) : Runs key v U 0 ∅ c := by
  have lv (j) : lvl 0 ∅ j = 0 := lvl_out (notMem_empty j)
  have no (j) : ages (viewed c) j one = [] := List.filterMap_eq_nil_iff.2 fun e m => by
    rcases e with ⟨i, run, x, ⟨_, _, _ | ⟨t, r, k⟩, _, _, _, _⟩, l⟩ | _
    · rfl
    · exact if_neg fun u => one_ne (u.2.symm.trans ((marks _ _ _ _ _ m).2.2 _ rfl).2)
    · rfl
  refine ⟨cl, fun j => ?_, fun _ _ _ _ _ h => ⟨.inl (marks _ _ _ _ _ h).1, (marks _ _ _ _ _ h).2.1, fun z w => .inl ((marks _ _ _ _ _ h).2.2 z w)⟩, fun j => ⟨line j, by rw [no]; exact .nil, by rw [no]; nofun⟩, st,
    fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega⟩
  rw [lv]; exact ⟨(desk j).1, fun _ => (desk j).2.1, (desk j).2.2, by omega⟩
theorem Runs.ends {c : Board} (ok : U.Ok key v) (home : key.committee = 0) (h : Runs key v U 25 ∅ c) : Budget (viewed c) ∧ Capped (viewed c) ∧ Stored (viewed c) key ∧
    ¬ RealKem.Twice kem W (asRead c) ∧ ¬ Split c ∧ Excused (viewed c) key note ∧ Yields Chain.table (viewed c) (tb key) key note one (Run.Later.signature key) := by
  have lv (j) : lvl 25 ∅ j = 25 := lvl_out (notMem_empty j)
  have ran {t rid} (v : Ran (viewed c) t rid) : t = tK ∧ rid = 0 ∨ t = tb key ∧ rid = one := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2.2 _ e
  have clean : ¬ (viewed c).Corrupt s0 := fun u => by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  refine ⟨fun t rid v => ?_, ⟨⟨?_, ?_⟩, fun _ _ _ _ _ _ v => (h.marks _ _ _ _ _ v).1.elim nofun (nomatch ·.1), trusted fun _ _ _ _ _ v => (h.marks _ _ _ _ _ v).2.1⟩, h.stored,
    fun ⟨i, _, x, u, y, v, _, w⟩ => ?_, h.clear.whole,
    ⟨key, (tb key).signers, [0], h.stored, rfl, rfl, rfl, by rw [home, trio_on0]; exact subset_univ _, by rw [home, Run.signers_card]; rfl,
      fun j _ => ⟨j, rfl, 0, h.approved j (by rw [lv]; omega)⟩⟩,
    ⟨s2, mem_sdiff.2 ⟨mem_univ _, by rw [Run.signers_eq]; decide⟩⟩, _, _, _,
    fun i m => ⟨h.sealed i (by rw [lv]; omega), ?_⟩, fun i m => ⟨h.first i (by rw [lv]; omega) m, h.fourth i (by rw [lv]; omega) m, Run.Later.shown ok m⟩, by rw [fixed_finish, Run.Filing.signed ok]⟩
  · rcases ran v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s0, mem_union_left _ (by rw [show tK.parties = univ from trio_on0]; exact mem_univ _), clean, (h.line _).1⟩
    · exact ⟨s0, by show s0 ∈ (tb key).signers; rw [Run.signers_eq]; decide, clean, (h.line _).2.1⟩
  · exact (Set.ncard_le_ncard (t := {0}) fun rid v => by obtain ⟨_, v⟩ := v; exact (ran v).elim (·.2) (nomatch ·.1)).trans (by rw [Set.ncard_singleton]; decide)
  · exact (Set.ncard_le_ncard (t := ∅) fun rid v => by obtain ⟨_, _, _, v⟩ := v; exact (ran v).elim (nomatch ·.1) (nomatch ·.1)).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)
  · exact w ((h.clear.made i x u).trans (h.clear.made i y v).symm)
  · rw [if_neg (mem_sdiff.1 m).2, List.length_append, Byte.pack_length, show (zeros 272).length = 272 from List.length_replicate]; decide
section
variable {g : Oracles} {T' : Table Tri} {m : Mac}
/-- A step of the game is the step of the desk on the order o. -/
theorem follows_any {c : Board} {i x o} (h : Clear c) (st : x.isLeft → ∀ t, ¬ c.log.Started i 0 t)
    (od : eval (tbl g T T' m) (x.elim (pure ∘ .inl) fun b => .inr <$> order pk kem i (keptOf roster (c.state i).1.1.2) b : Octets Tri (Command (types Tri Unit) ⊕ Order Tri)) = o)
    (ab : ∀ p t s parts about, o = .inr (.start p t s parts about) → about = (roster, roster)) : let y := eval (asks g T T' m i) ((c.state i).1.1.2.step i W o)
    ∃ u v, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i ((((0, 0), y.2), u), v), c.shared⟩
      eval (tbl g T T' m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c' := by
  intro y
  obtain ⟨e, gd⟩ := gives_via (gives_wish (g := g) (T := T) (T' := T') (m := m) (i := i)) ((c.state i).1.1.2.step i W o) (c.state i).1.2 ⟨h.pk i, h.made i⟩
  obtain ⟨l, sv, nt⟩ := serve_all (g := g) (T := T) (T' := T') (m := m) ((((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)).serve (RealKem.Purse.use kem i) (c.state i).1.2) (h.tops i)
  obtain ⟨hm, kp⟩ := kept_eval (asks g T T' m i) (step_kept (W := W) (h.homed i) o fun p t s parts about u => .inl (ab _ _ _ _ _ u))
  refine ⟨(did g T T' m i (((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)) (c.state i).1.2).2, (l, (c.state i).2.2.after y.1), ?_,
    fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u), fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [Model.answer, if_pos ⟨h.clean i, trivial, st⟩, eval_bind, eval_bind]
    have : eval (tbl g T T' m) (((onBytes kem Tri).step i 0 x () (c.state i)).serve ((onBytes kem Tri).link c.log.Corrupt i) c.shared) =
        (((y.1, []), (((0, 0), y.2), (did g T T' m i (((c.state i).1.1.2.step i W o).via (Wish.real i 0 0)) (c.state i).1.2).2), l, (c.state i).2.2.after y.1), c.shared) := by
      refine (eval_linked _ _ _).trans (congrArg (·, c.shared) ?_)
      rw [eval_bind, h.pk i, h.kept i, od, eval_map, h.zero i]
      erw [sv]
      exact congrArg (fun z : Said Tri × Desk Tri => ((z.1, []), (((0, 0), z.2), _), l, (keptOf _ _).after z.1)) e
    erw [this]; dsimp only [eval_pure]; congr!
  all_goals by_cases u : j = i
  all_goals first | (subst u; dsimp only; rw [update_self]) | (dsimp only; rw [update_of_ne u])
  exacts [h.zero j, gd.1, h.pk j, gd.2, h.made j, nt, h.tops j, hm, h.homed j, by rw [h.kept]; exact kp, h.kept j]
theorem holds_zero (l) : funs T T' (hashIn "holds" l) = (0 : Dig) := hash_other (by decide +kernel) l
theorem order_move {n D c j} (h : Runs key v U n D c) (home : key.committee = 0) :
    eval (tbl g T T' m) ((moveAt key U n j).elim (pure ∘ .inl) fun b => .inr <$> order pk kem j (keptOf roster (c.state j).1.1.2) b : Octets Tri (Command (types Tri Unit) ⊕ Order Tri)) =
      orderFor key (moveAt key U n j) := by
  unfold moveAt
  split_ifs with c₁ c₂ c₃
  · obtain ⟨r, e⟩ := (h.desk j).named
    exact order_at (.inr (.inr (.inl ⟨rfl, home, (v j, r), by simp [e]⟩)))
  · rfl
  · show Sum.inr (Order.feed 1 (.sign 0 (encode [[0], 255 :: List.ofFn (funs T T' (hashIn "holds" [reported key])), reported key]))) = _
    rw [holds_zero, ← zeros_eq]; rfl
  · have := not_sign (U := U) (key := key) (j := j) (n := ageAt n) (by unfold ageAt; split_ifs <;> omega)
    generalize U.feed key (ageAt n) j = y at this ⊢
    cases y <;> first | rfl | exact (this _ _ rfl).elim
end
theorem runs_split {S : Plot} (ok : S.Ok) (ok' : U.Ok S.key S.v) : ∃ l₀ l, (∀ x ∈ l₀, ∃ n < 32, x.2 = .inr (bid S n x.1)) ∧ (∀ x ∈ l, ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧
    ∀ m, Runs S.key S.v U 0 ∅ (told (tbl S.g S.T U.T m) l₀ start) ∧ Runs S.key S.v U 25 ∅ (told (tbl S.g S.T U.T m) l (told (tbl S.g S.T U.T m) l₀ start)) := by
  obtain ⟨l₀, s₀, h₀⟩ := stands_at ok (T' := U.T) (o := tbl S.g S.T U.T) (fun m => ⟨_, asks S.g S.T U.T m, valued, fun _ => calm, followsAt m⟩) 32 le_rfl
  have lv (j) : lvl 32 ∅ j = 32 := lvl_out (notMem_empty j)
  have first (m) : Runs S.key S.v U 0 ∅ (told (tbl S.g S.T U.T m) (l₀.map fun x => (x.1, .inr x.2)) start) := by
    rw [told_bids]
    have h := h₀ m
    refine runs_start h.clear (fun j => ?_) h.marks (fun j => (h.line j).1) (h.stored ⟨s0, lv _⟩)
    obtain ⟨a, -, b, -, c⟩ := h.desk j
    rw [lv] at c
    exact ⟨a, b, (if_neg (by omega)).mp c⟩
  suffices ∃ l, (∀ x ∈ l, ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧ ∀ m, Runs S.key S.v U 25 ∅ (told (tbl S.g S.T U.T m) l (told (tbl S.g S.T U.T m) (l₀.map fun x => (x.1, .inr x.2)) start)) by
    obtain ⟨l, s, h⟩ := this
    refine ⟨_, l, fun x u => ?_, s, fun m => ⟨first m, h m⟩⟩
    obtain ⟨y, w, rfl⟩ := List.mem_map.1 u
    obtain ⟨n, a, b⟩ := s₀ y w
    exact ⟨n, a, congrArg Sum.inr b⟩
  refine all_rounds (N := 25) (P := fun n D => ∃ l, (∀ x ∈ l, ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧
      ∀ m, Runs S.key S.v U n D (told (tbl S.g S.T U.T m) l (told (tbl S.g S.T U.T m) (l₀.map fun x => (x.1, .inr x.2)) start)))
    (fun n hn D j hj ⟨l, s, h⟩ => ⟨l ++ [(j, moveAt S.key U n j)], fun x u => (List.mem_append.1 u).elim (s x) fun u => ⟨n, hn, by rw [List.mem_singleton.1 u]⟩, fun m => ?_⟩)
    (fun n _ ⟨l, s, h⟩ => ⟨l, s, fun m => (h m).next⟩) ⟨[], nofun, first⟩ 25 le_rfl
  have h := h m
  rw [told_snoc]
  generalize told (tbl S.g S.T U.T m) l _ = c at h ⊢
  obtain ⟨u, u', e, cl⟩ := follows_any (g := S.g) (T := S.T) (T' := U.T) (m := m) (i := j) (x := moveAt S.key U n j) h.clear (fun left t w => by
    obtain ⟨o, l, mm⟩ := w
    have := (h.marks j 0 (.inl t) o l (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, mm, rfl⟩, rfl⟩)).1
    rw [lvl_out hj] at this
    refine this.elim nofun fun v => ?_
    revert left; unfold moveAt; split_ifs <;> first | omega | nofun) (order_move h ok.home) fun p t s parts about e => by
      revert e; unfold moveAt; split_ifs <;> intro e <;> cases e <;> rfl
  have dk := h.desk j; rw [lvl_out hj] at dk
  have lift {y} (V : Valued y S.g S.T U.T) : Valued y Chain.table S.T U.T := ok.table ▸ V
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := moves ok' ok.home (lift (valued (m := m))) calm hn dk
  dsimp only
  rw [e]
  exact h.step hj cl d₁ d₂.1 d₂.2 d₃ d₄ d₅
theorem told_append (o l l') (c : Board) : told o (l ++ l') c = told o l' (told o l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [List.cons_append, told_cons, told_cons, ih]
theorem runs_at {S : Plot} (ok : S.Ok) (ok' : U.Ok S.key S.v) : ∃ l, (∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧
    ∀ m, Runs S.key S.v U 25 ∅ (told (tbl S.g S.T U.T m) l start) :=
  let ⟨l₀, l, a, b, h⟩ := runs_split ok ok'; ⟨l₀ ++ l, fun x u => (List.mem_append.1 u).imp (a x) (b x), fun m => told_append .. ▸ (h m).2⟩
theorem Runs.keeps {c : Board} {g : Oracles} {T T' : Table Tri} (h : Runs key v U 25 ∅ c) (i) : ∃ name about, (name, key, about) ∈ (c.state i).2.2 ∧
    reported key = reportOn (List.ofFn (funs T T' (hashIn "cohort" [about]))) name key (text "moulin-h-1") [] := by
  obtain ⟨r, e⟩ := (h.desk i).named
  exact ⟨zeros 64, roster, by rw [h.clear.kept, keptOf, e]; exact .head _, by rw [cohort_zero, ← zeros_eq]; rfl⟩
theorem signs : FileSigns := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨l, -, h⟩ := runs_at ok ok'
  refine ⟨Tri, kem, S.g, funs S.T U.T, spares S.T U.T, l, S.key, reported S.key, one, Run.Later.signature S.key, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, ok.home ▸ trio_on0, rfl, rfl, tri_fits, fun m => ?_⟩
  obtain ⟨e₁, e₂, e₃, e₄, e₀, e₅, e₇⟩ := (h m).ends ok' ok.home
  have nt : (255 :: List.ofFn (funs S.T U.T (hashIn "holds" [reported S.key])) : Bytes) = note := by rw [holds_zero, ← zeros_eq]; rfl
  refine ⟨eval (tbl S.g S.T U.T m) ((telling kem l).serve rule.answer start), ?_, ?_⟩
  · rw [Model.play, Hop.fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact Run.eval_mem _ _⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  dsimp only
  rw [nt]
  exact ⟨e₁, e₂, e₃, e₄, e₀, e₅, (h m).keeps (g := S.g), fun i u => (h m).bid i (by rw [lvl_out (notMem_empty i)]; omega) u, ok.table ▸ e₇, ok.table ▸ Run.Later.valid S.key note⟩
set_option exponentiation.threshold 2100 in
theorem refused : FalseRefused := fun G W i d p k numbers msg report a br no => by
  have dc : decodeParts (encode [numbers, msg, report]) = some [numbers, msg, report] :=
    MoulinHelped.Byte.decode_encode _ ((br.2 _ (.head _)).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  cases e : d.procs p with
  | none => simp only [Desk.step, Desk.give, e, Option.elim, eval_bind, eval_pure, Option.any_none, Bool.false_eq_true, if_false]; rfl
  | some x =>
    have rd : eval a (x.reads i W (.sign k (encode [numbers, msg, report]))) = .layer .pass := by
      have no := no x e
      obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := x
      cases t with
      | batch S key K =>
        have af : ∃ S' K', (Task.batch S key K : Task G).afterCommit = .batch S' key K' := by unfold Task.afterCommit; first | exact ⟨_, _, rfl⟩ | (split <;> first | exact ⟨_, _, rfl⟩ | simp_all)
        obtain ⟨S', K', af⟩ := af
        simp only [Seat.reads, if_true, Proc.reads, dc, old, eval_map, filed, af]
        rw [if_neg fun ⟨o, u⟩ => no key rfl o u]; rfl
      | _ => rfl
    have tk : eval a (x.take i W d.armed (.layer .pass)) = none := by
      unfold Seat.take; dsimp only; split_ifs
      · rw [eval_map]; unfold Proc.take; split_ifs <;> rfl
      · rfl
    simp only [Desk.step, Desk.give, e, Option.elim, eval_bind, eval_pure, rd, tk, Option.any_some]
    rw [if_neg (by simp [Seat.falls, Proc.falls])]
    simp only [Desk.byPlace]; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing.Filing
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
theorem file_signs : FileSigns := Filing.signs
theorem false_report_refused : FalseRefused := Filing.refused
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
