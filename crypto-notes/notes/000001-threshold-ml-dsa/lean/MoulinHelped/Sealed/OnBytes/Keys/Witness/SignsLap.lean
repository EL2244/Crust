import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsDesk
/-! # The network takes machines that hold their shares to a signature -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel Before request)
variable {key : KeyInfo} {v : Sit → Vals} {U : Sequel}

abbrev viewed (c : Board) : Log (layered W) := (RealKem.plain (asRead c)).log
/-- The state after the moves l. -/
def told (o : (z : Octet Tri) → Octet.Ans Tri z) (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (c : Board) : Board := (eval o ((telling site kem l).serve rule.answer c)).2
theorem told_cons (o x l) (c : Board) : told o (x :: l) c = told o l (eval o (rule.answer (.step x.1 0 x.2) c)).2 :=
  congrArg Prod.snd (eval_bind o (rule.answer (.step x.1 0 x.2) c) fun r => (telling site kem l).serve rule.answer r.2)
theorem told_snoc (o l x) (c : Board) : told o (l ++ [x]) c = (eval o (rule.answer (.step x.1 0 x.2) (told o l c))).2 := by
  induction l generalizing c with
  | nil => exact told_cons ..
  | cons y l ih => rw [List.cons_append, told_cons, ih, told_cons]
theorem viewed_step (c : Board) (i x y st sh) : viewed ⟨c.log.add (.step i 0 x y []), st, sh⟩ = (viewed c).add (.step i 0 (x.map id fun _ => .copy 0 0) y []) := rfl
theorem ages_step (w : Log (layered W)) (i x) (y : Said Tri) (j rid) :
    ages (w.add (.step i 0 x y [])) j rid = (if i = j then ((y.mark.filter (·.2.1 = rid)).map (·.2.2)).toList else []) ++ ages w j rid := by
  obtain ⟨_, _, _ | ⟨_, r, k⟩, _, _⟩ := y
  · simp [ages, Log.add]
  · by_cases u : i = j <;> by_cases v : r = rid <;> simp [ages, Log.add, u, v, Option.filter]
variable (key v U) in
/-- Each party stands at its level. -/
structure Runs (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j, Placed key v U (lvl n D j) j (c.state j).1.2)
  marks : ∀ i run x y l, .step i run x y l ∈ (viewed c).events → (x = .inr (.copy 0 0) ∨ x = .inl (.sign (asked key)) ∧ 20 < lvl n D i) ∧
    ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tb key ∧ z.2.1 = one
  line : ∀ j, (ages (viewed c) j 0).Nodup ∧ (ages (viewed c) j one).Nodup ∧ ∀ k ∈ ages (viewed c) j one, k < ageAt (lvl n D j)
  stored : Stored (viewed c) key
  approved : ∀ j, 20 < lvl n D j → (viewed c).Started j 0 (.sign (asked key))
  sealed : ∀ j, 19 < lvl n D j → Spoke (viewed c) j (tb key) one 18 (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm Run.help)
  first : ∀ j, 21 < lvl n D j → j ∈ (tb key).signers → Spoke (viewed c) j (tb key) one 19 (pack [(true, 1536)] (U.W 0 j).sum)
  fourth : ∀ j, 24 < lvl n D j → j ∈ (tb key).signers → Spoke (viewed c) j (tb key) one 22 (pack [(false, 1280)] (U.W 3 j).sum)
theorem Runs.step {n D c j} (h : Runs key v U n D c) (hj : j ∉ D) {y : Said Tri} {d u}
    (cl : Clear ⟨c.log.add (.step j 0 (moveAt key U n j) y []), update c.state j (((0, 0), d), u), c.shared⟩)
    (d₁ : Placed key v U (n + 1) j d) (d₂ : y.mark = markAt key n j) (d₃ : n = 19 → y.word = .octets (zeros 272 ++ if j ∈ (tb key).signers then [] else pack termForm Run.help))
    (d₄ : n = 21 → j ∈ (tb key).signers → y.word = .octets (pack [(true, 1536)] (U.W 0 j).sum))
    (d₅ : n = 24 → j ∈ (tb key).signers → y.word = .octets (pack [(false, 1280)] (U.W 3 j).sum)) :
    Runs key v U n (insert j D) ⟨c.log.add (.step j 0 (moveAt key U n j) y []), update c.state j (((0, 0), d), u), c.shared⟩ := by
  have up (i) : lvl n D i ≤ lvl n (insert j D) i := by unfold lvl; simp only [mem_insert]; split_ifs <;> first | omega | tauto
  have both (k : ℕ) (i) (v : k < lvl n (insert j D) i) : k < lvl n D i ∨ i = j ∧ n = k := by
    by_cases w : i = j
    · subst w; rw [lvl_self] at v; rw [lvl_out hj]
      exact (Nat.lt_succ_iff_lt_or_eq.1 v).imp_right fun e => ⟨rfl, e.symm⟩
    · exact .inl (lvl_other w ▸ v)
  refine ⟨cl, fun i => ?_, fun i run x z l v => ?_, fun i => ?_, ?_, fun i v => (both 20 i v).elim (fun v => ?_) fun w => ?_, fun i v => (both 19 i v).elim (fun v => ?_) fun w => ?_,
    fun i v m => (both 21 i v).elim (fun v => ?_) fun w => ?_, fun i v m => (both 24 i v).elim (fun v => ?_) fun w => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [lvl_self, update_self]; exact d₁
    · dsimp only; rw [lvl_other v, update_of_ne v]; exact h.desk i
  · rcases List.mem_cons.1 v with v | v
    · cases v
      refine ⟨?_, fun z w => ?_⟩
      · rw [lvl_self]; unfold moveAt; split_ifs
        exacts [.inl rfl, .inr ⟨rfl, by omega⟩, .inl rfl]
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
  · obtain ⟨run, x, y, l, t, t'⟩ := h.fourth i v m; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂.trans (if_neg (by simp [m])), d₅ rfl m⟩
theorem Runs.next {n c} (h : Runs key v U n univ c) : Runs key v U (n + 1) ∅ c :=
  ⟨h.clear, fun j => lvl_next n j ▸ h.desk j, fun i run x y l v => lvl_next n i ▸ h.marks i run x y l v, fun j => lvl_next n j ▸ h.line j, h.stored,
    fun j => lvl_next n j ▸ h.approved j, fun j => lvl_next n j ▸ h.sealed j, fun j => lvl_next n j ▸ h.first j, fun j => lvl_next n j ▸ h.fourth j⟩
theorem Runs.may {n D c j} (h : Runs key v U n D c) (hj : j ∉ D) : May key c j (moveAt key U n j) := by
  unfold moveAt May
  split_ifs with c₁ c₂
  · obtain ⟨r, e⟩ := (h.desk j).named
    exact .inr (.inr (.inl ⟨rfl, by simp [e]⟩))
  · refine .inr (.inr (.inr ⟨⟨_, rfl⟩, fun t ⟨o, l, m⟩ => ?_⟩))
    have := (h.marks j 0 (.inl t) o l (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩)).1
    rw [lvl_out hj] at this
    exact this.elim nofun fun v => by omega
  · exact .inr (.inl ⟨_, _, rfl⟩)
/-- The run starts where key generation has ended. -/
theorem runs_start {c : Board} (cl : Clear c) (desk : ∀ j, let d := (c.state j).1.2; d.armed = [] ∧ d.procs 1 = none ∧ ∃ ring, d.named = [(zeros 64, key, v j, ring)])
    (marks : ∀ i run x y l, .step i run x y l ∈ (viewed c).events → x = .inr (.copy 0 0) ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0)
    (line : ∀ j, (ages (viewed c) j 0).Nodup) (st : Stored (viewed c) key) : Runs key v U 0 ∅ c := by
  have lv (j) : lvl 0 ∅ j = 0 := lvl_out (notMem_empty j)
  have no (j) : ages (viewed c) j one = [] := List.filterMap_eq_nil_iff.2 fun e m => by
    rcases e with ⟨i, run, x, ⟨_, _, _ | ⟨t, r, k⟩, _, _⟩, l⟩ | _
    · rfl
    · exact if_neg fun u => one_ne (u.2.symm.trans ((marks _ _ _ _ _ m).2 _ rfl).2)
    · rfl
  refine ⟨cl, fun j => ?_, fun _ _ _ _ _ h => ⟨.inl (marks _ _ _ _ _ h).1, fun z w => .inl ((marks _ _ _ _ _ h).2 z w)⟩, fun j => ⟨line j, by rw [no]; exact .nil, by rw [no]; nofun⟩, st,
    fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega⟩
  rw [lv]; exact ⟨(desk j).1, fun _ => (desk j).2.1, (desk j).2.2, by omega⟩
attribute [local irreducible] each points least in
theorem still_pick (r A mu wt) : NoDraw (pickOffset r hash A mu wt : X _) := by
  have a (f : Fin 16 → Bytes) {β : Type} (u : Common.Out → β) : NoDraw (each 16 fun j => u <$> hash (f j) : X _) := Hop.noDraw_each fun _ _ => trivial
  unfold pickOffset
  exact Hop.noDraw_bind (a _ _) fun _ => Hop.noDraw_bind (a _ _) fun _ => Hop.noDraw_pure _
theorem still_digest (pk m) : NoDraw (digest hash pk m : X _) := fun _ _ => trivial
attribute [local irreducible] pickOffset digest in
theorem fixed_finish (t : Task Tri) (key msg d w₁ w₄) : fixed Chain.table (finish t key msg d w₁ w₄) = .pure (eval Chain.table (finish t key msg d w₁ w₄)) := by
  refine Hop.fixed_eval _ ?_
  unfold finish
  exact Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (still_digest ..) fun _ => Hop.noDraw_bind (still_pick ..) fun _ => Hop.noDraw_pure _
theorem Runs.ends {c : Board} (ok : U.Ok key v) (home : key.committee = 0) (h : Runs key v U 25 ∅ c) : Budget (viewed c) ∧ Capped (viewed c) ∧ Stored (viewed c) key ∧
    ¬ RealKem.Twice kem W (asRead c) ∧ Excused (viewed c) key [] ∧ ¬ Excused (viewed c) key [0] ∧ Yields Chain.table (viewed c) (tb key) key [] one (Run.Later.signature key) := by
  have lv (j) : lvl 25 ∅ j = 25 := lvl_out (notMem_empty j)
  have ran {t rid} (v : Ran (viewed c) t rid) : t = tK ∧ rid = 0 ∨ t = tb key ∧ rid = one := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2 _ e
  have clean : ¬ (viewed c).Corrupt s0 := fun u => by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  refine ⟨fun t rid v => ?_, ⟨⟨?_, ?_⟩, fun _ _ _ _ _ _ v => (h.marks _ _ _ _ _ v).1.elim nofun (nomatch ·.1)⟩, h.stored, fun ⟨i, _, x, u, y, v, _, w⟩ => ?_,
    ⟨key, (tb key).signers, [0], h.stored, rfl, rfl, rfl, by rw [home, trio_on0]; exact subset_univ _, by rw [home, Run.signers_card]; rfl,
      fun j _ => ⟨j, rfl, 0, h.approved j (by rw [lv]; omega)⟩⟩,
    fun ⟨key', P, ts, _, _, _, _, _, big, ap⟩ => ?_, ⟨s2, mem_sdiff.2 ⟨mem_univ _, by rw [Run.signers_eq]; decide⟩⟩, _, _, _,
    fun i m => ⟨h.sealed i (by rw [lv]; omega), ?_⟩, fun i m => ⟨h.first i (by rw [lv]; omega) m, h.fourth i (by rw [lv]; omega) m, Run.Later.shown ok m⟩, by rw [fixed_finish, Run.Later.signed ok]⟩
  · rcases ran v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s0, mem_union_left _ (by rw [show tK.parties = univ from trio_on0]; exact mem_univ _), clean, (h.line _).1⟩
    · exact ⟨s0, by show s0 ∈ (tb key).signers; rw [Run.signers_eq]; decide, clean, (h.line _).2.1⟩
  · exact (Set.ncard_le_ncard (t := {0}) fun rid v => by obtain ⟨_, v⟩ := v; exact (ran v).elim (·.2) (nomatch ·.1)).trans (by rw [Set.ncard_singleton]; decide)
  · exact (Set.ncard_le_ncard (t := ∅) fun rid v => by obtain ⟨_, _, _, v⟩ := v; exact (ran v).elim (nomatch ·.1) (nomatch ·.1)).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)
  · exact w ((h.clear.made i x u).trans (h.clear.made i y v).symm)
  · obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) big.ge)
    obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
    exact (h.marks _ _ _ _ _ m).1.elim nofun fun v => by have := v.1; simp [asked] at this
  · rw [if_neg (mem_sdiff.1 m).2, List.length_append, Byte.pack_length, show (zeros 272).length = 272 from List.length_replicate]; decide
theorem fixed_through {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (h : ∀ z, fixed g' (r z) = .pure (g z)) (p : Prog Z V α) : fixed g' (p.via r) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (Hop.fixed_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _)
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
