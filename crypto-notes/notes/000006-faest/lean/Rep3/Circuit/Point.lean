import Rep3.Circuit.Schedule
/-! A program logic for whole listings. -/
namespace Faest.Rep3.Point
open Sched
variable {P : Program} {n : Nat} {input : (i : Party) → BitVec (P.inputs i)} {coins : BitVec P.coins} {st : Nat} {drawn : List Nat}
  {ended : Bool} (p : Point P n input coins st drawn ended) {L : Listing} {Q : Output → Prop} {α : Type}
attribute [local irreducible] K.bit K.coord Subfield.proj

private def first (P : Program) (n input coins) (masks : Name → K) : Point P n input coins 0 [] false :=
  ⟨masks, [], .start fun i => (input i).getLsbD,
    ⟨each_nil, .nil, nofun, each_nil, fun w h => by cases w <;> (first | exact .input | simp [Defined] at h), rfl⟩,
    by simp, nofun, fun _ _ _ => rfl, nofun⟩

theorem start (n : Nat) (h : ∀ input coins (p : Point P n input coins 0 [] false), p.Good L (· = P.run input coins)) : L.Valid P :=
  ⟨(h _ _ (first P n (fun _ => 0) 0 fun _ => 0)).branch, fun input coins masks => (h _ _ (first P n input coins masks)).out⟩

theorem Good.imp {p : Point P n input coins st drawn ended} {Q' : Output → Prop} (h : p.Good L Q) (k : ∀ o, Q o → Q' o) : p.Good L Q' :=
  ⟨h.1, k _ h.2⟩

theorem done (p : Point P n input coins st drawn true) (h : Q ⟨[], fun _ => []⟩) : p.Good .done Q := ⟨fun _ b => by
  cases b; rw [List.append_nil]
  exact ⟨p.inv.allowed, p.inv.names, p.ends rfl, fun b q a e o _ w k u => (p.inv.masks b q a e o w u).path p.inv.names k⟩, h⟩

/-! ## Inputs and coins -/

private theorem element {m} (v : BitVec m) (a : Nat) (wire : Nat → Wire)
    (h : ∀ c, c < n → Defined P.inputs p.before (wire c) ∧ p.s.val (wire c) = .ofBool (v.getLsbD (a + c))) :
    (Aff p.R fun s => GF.mk (bvOfFn n fun c => K.bit (s.val (wire c)))) ∧
      GF.mk (bvOfFn n fun c => K.bit (p.s.val (wire c))) = ⟨v.extractLsb' a n⟩ :=
  ⟨.toField (.bvOfFn fun c hc => (aff_wire (h c hc).1).bit), congrArg _ (eq_bvOfFn fun c hc => by
    rw [(h c hc).2, K.bit_ofBool, BitVec.getLsbD_extractLsb', decide_eq_true hc]; rfl).symm⟩

theorem inputAt (i : Party) (j : Nat) (h : n * (j + 1) ≤ P.inputs i) :
    Aff p.R (inputElement n i j) ∧ inputElement n i j p.s = ⟨(input i).extractLsb' (n * j) n⟩ :=
  p.element _ _ (fun c => .input i (n * j + c)) fun c _ =>
    have : n * j + c < P.inputs i := by rw [Nat.mul_succ] at h; omega
    ⟨this, p.inputVal _ _ this⟩

theorem coinAt (j : Nat) (h : j ∈ drawn) : Aff p.R (coinElement n j) ∧ coinElement n j p.s = ⟨coins.extractLsb' (n * j) n⟩ :=
  p.element _ _ (fun c => .coin (n * j + c)) fun c hc => have := (p.isDrawn _).2 ⟨j, h, c, hc, rfl⟩; ⟨this, p.coinVal _ this⟩

private theorem quiet {l m : List Instr} (h : Inv P st l) (none : products m = []) (no : ∀ n F, .mask n F ∉ m)
    (ok : Each (fun b => Instr.Allowed P.inputs P.coins (l ++ b)) m) : Inv P st (l ++ m) := by
  have e : products (l ++ m) = products l := by simp [none]
  refine ⟨each_append.2 ⟨h.allowed, ok⟩, e ▸ h.names, e ▸ h.old, e ▸ h.masks,
    e ▸ fun w d => (defined_append.1 d).elim (h.clean w) fun d => ?_, ?_⟩
  · cases w <;> first | exact .coin | simp [Defined, none, no] at d
  · rw [unchecked, List.foldl_append, ← unchecked, h.checked]
    clear e no ok
    induction m with
    | nil => rfl
    | cons i m ih =>
      rw [products_cons, List.append_eq_nil_iff] at none
      cases i with
      | layer ps => cases (show ps = [] from none.1); exact ih none.2
      | _ => exact ih none.2

private theorem coin_val {cs : Nat → Bool} {masks} {l : List Instr} {c} (h : .coin c ∈ l) (s) :
    (runAll cs masks l s).val (.coin c) = .ofBool (cs c) := by
  induction l generalizing s with
  | nil => cases h
  | cons i l ih =>
    by_cases k : .coin c ∈ l
    · exact ih k _
    cases (List.mem_cons.1 h).resolve_right k
    rw [runAll_cons, run_val (w := .coin c) k]; exact ite_eq_left rfl

/-- The point after `body`. -/
private def after (body : List Instr) {st' drawn'} (ended' : Bool) (inv : Inv P st' (p.before ++ body))
    (d : ∀ c, .coin c ∈ p.before ++ body ↔ ∃ j ∈ drawn', ∃ b, b < n ∧ c = n * j + b)
    (e : ended' = true → ∃ i, (p.before ++ body).getLast? = some i ∧ i.isOpening = true) : Point P n input coins st' drawn' ended' :=
  ⟨p.masks, p.before ++ body, runAll coins.getLsbD p.masks body p.s, inv, d, e,
    fun i j h => (run_val (w := .input i j) (Nat.not_lt_zero _)).trans (p.inputVal i j h), fun c h => by
      by_cases k : .coin c ∈ body
      · exact coin_val k _
      · exact (run_val (w := .coin c) k).trans (p.coinVal c ((List.mem_append.1 h).resolve_right k))⟩

private theorem after_extends {body st' drawn' ended' inv d e} :
    let q : Point P n input coins st' drawn' ended' := p.after body ended' inv d e; Extends p.R p.s q.R q.s :=
  have f := fresh inv.allowed inv.names
  extend (fun w k => ⟨defined_append.2 (.inl k), run_val (f.1 w k)⟩)
    fun n k => ⟨show Publishes (products (_ ++ _)) n from products_append ▸ publishes_append.2 (.inl k), run_pub (f.2 n k)⟩

private theorem seq {body st' drawn' ended' inv d e} (no : ∀ i ∈ body, i.isOpening = false)
    (h : (p.after body ended' inv d e : Point P n input coins st' drawn' ended').Good L Q) : p.Good (.seq body L) Q := by
  have b (rest) (k : (Listing.seq body L).Branch rest) : ∃ r, rest = body ++ r ∧ L.Branch r := by
    clear h no inv d e
    induction body generalizing rest with
    | nil => exact ⟨_, rfl, k⟩
    | cons i body ih => cases k with | step _ _ k => obtain ⟨r, rfl, k'⟩ := ih _ k; exact ⟨r, rfl, k'⟩
  have r (s) : (Listing.seq body L).run coins.getLsbD p.masks s = L.run coins.getLsbD p.masks (runAll coins.getLsbD p.masks body s) := by
    clear h b inv d e
    induction body generalizing s with
    | nil => rfl
    | cons i body ih =>
      rw [runAll_cons, ← ih fun j h => no j (.tail _ h)]
      have := no i (.head _)
      cases i <;> first | (cases this; done) | rfl
  refine ⟨fun rest k => ?_, r _ ▸ h.out⟩
  obtain ⟨r, rfl, k'⟩ := b rest k
  rw [← List.append_assoc]; exact h.branch r k'

private theorem drawing {js : List Nat} (nd : js.Nodup) (new : ∀ j ∈ js, j ∉ drawn ∧ n * (j + 1) ≤ P.coins) :
    ∃ q : Point P n input coins st (js ++ drawn) false, Extends p.R p.s q.R q.s ∧ ∀ L Q, q.Good L Q → p.Good (.drawElements n js L) Q := by
  have div {j j' b b'} (h : b < n) (h' : b' < n) (e : n * j + b = n * j' + b') : j = j' := by
    simpa [Nat.mul_add_div (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, Nat.div_eq_of_lt h'] using congrArg (· / n) e
  unfold Listing.drawElements Listing.draw
  generalize e : (js.flatMap fun j => tab n (n * j + ·)) = cs
  have mem (c) : c ∈ cs ↔ ∃ j ∈ js, ∃ b, b < n ∧ c = n * j + b := by subst e; simp [tab, eq_comm]
  have nodup : cs.Nodup := e ▸ List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_map.2 (List.nodup_range.imp (by omega)),
    nd.imp fun ne => by
      simp only [tab, List.forall_mem_map, List.mem_range]; exact fun _ h _ h' e => ne (div h h' e)⟩
  have inv : Inv P st (p.before ++ cs.map .coin) := by
    refine quiet p.inv (by simp [products, List.flatMap_map, Instr.products]) (by simp) (each_map.2 fun b c a e => ?_)
    obtain ⟨j, hj, x, hx, rfl⟩ := (mem c).1 (by simp [e])
    refine ⟨by have := (new j hj).2; rw [Nat.mul_succ] at this; omega, fun h => (List.mem_append.1 h).elim (fun h => ?_) fun h => ?_⟩
    · obtain ⟨j', h, _, hx', e⟩ := (p.isDrawn _).1 h
      exact (new j hj).1 (div hx hx' e ▸ h)
    · exact (List.nodup_append.1 (e ▸ nodup)).2.2 _ (by simpa using h) _ (.head _) rfl
  refine ⟨p.after _ false inv (fun c => ?_) nofun, p.after_extends, fun _ _ => p.seq (List.forall_mem_map.2 fun _ _ => rfl)⟩
  rw [List.mem_append, p.isDrawn, show Instr.coin c ∈ cs.map .coin ↔ c ∈ cs by simp, mem, or_comm]
  simp only [List.mem_append, or_and_right, exists_or]

theorem draw {js : List Nat} (nd : js.Nodup) (new : ∀ j ∈ js, j ∉ drawn ∧ n * (j + 1) ≤ P.coins)
    (k : ∀ q : Point P n input coins st (js ++ drawn) false, Extends p.R p.s q.R q.s → q.Good L Q) : p.Good (.drawElements n js L) Q :=
  have ⟨q, e, h⟩ := p.drawing nd new; h _ _ (k q e)

theorem nonempty (P : Program) (n input coins) {js : List Nat} (nd : js.Nodup) (h : ∀ j ∈ js, n * (j + 1) ≤ P.coins) :
    Nonempty (Point P n input coins 0 js false) :=
  have ⟨q, _⟩ := (first P n input coins fun _ => 0).drawing nd fun j k => ⟨nofun, h j k⟩; List.append_nil js ▸ ⟨q⟩

/-! ## Products -/

private def stageOf (stage : Nat) (b : Build α) (last : Nat) (hst : st ≤ stage) : Stage :=
  ⟨P, stage, p.before, (b.run stage 0).2, last, { p.inv with old := fun q h => Nat.lt_of_lt_of_le (p.inv.old q h) hst },
    (run_names stage b 0).1, fun g h => by obtain ⟨_, _, e⟩ := (run_names stage b 0).2 g h; rw [e]; rfl⟩

private theorem fits {stage : Nat} {b : Build α} (last : Nat) (hst : st ≤ stage) {Q : Frame → α → Prop}
    (k : ∀ Γ : Frame, Γ.last = last → Extends p.R p.s (Γ.At 0) Γ.s → Holds Γ b (Q Γ)) :
    ∀ g ∈ (b.run stage 0).2, (p.stageOf stage b last hst).Fit g :=
  let S := p.stageOf stage b last hst
  fun g h => S.fit ((holds_run (k (S.frame _) rfl ((S.inside_layers (List.range last)).enter coins.getLsbD p.masks p.s)) stage 0
    fun _ h f => ⟨h, S.solved_layers _ _ _ h (S.fit f)⟩).1 g h)

theorem netlist {stage : Nat} {b : Build α} (last : Nat) (hst : st ≤ stage)
    (k : ∀ Γ : Frame, Γ.last = last → Extends p.R p.s (Γ.At 0) Γ.s → Holds Γ b fun _ => True) :
    (b.run stage 0).2.rounds ≤ last ∧ Arranges (b.run stage 0).2 (byRound (b.run stage 0).2) :=
  ⟨rounds_le.2 fun g h => (p.fits last hst k g h).round, (p.stageOf stage b last hst).arranges_byRound (p.fits last hst k)⟩

theorem compute {sched : Scheduler} {stage : Nat} {b : Build α} {next : α → Listing} (last : Nat) (hs : sched.Sound) (hst : st ≤ stage)
    (k : ∀ Γ : Frame, Γ.last = last → Extends p.R p.s (Γ.At 0) Γ.s → Holds Γ b fun a =>
      ∀ q : Point P n input coins (stage + 1) drawn false, Extends (Γ.At last) Γ.s q.R q.s → q.Good (next a) Q) :
    p.Good (.compute sched stage b next) Q := by
  let S := p.stageOf stage b last hst
  have f := p.fits last hst k
  have A := arranges_check (hs _ (S.arranges_byRound f))
  have inv := Stage.next A f (by simp only [unchecked, List.foldl_append]; rfl)
  have h := (holds_run (k (S.frame _) rfl ((Stage.inside A).enter coins.getLsbD p.masks p.s)) stage 0
    fun g h _ => ⟨h, all_solved inv.allowed inv.names ((Stage.mem_body A).2 ⟨g, h, rfl⟩)⟩).2
  have d (c) : .coin c ∈ p.before ++ (sched S.N ++ [.check]) ↔ .coin c ∈ p.before :=
    List.mem_append.trans (or_iff_left fun h => have ⟨_, _, k⟩ := Stage.step_of A h; k)
  refine p.seq (fun i h => ?_) (h (p.after _ false inv (fun c => (d c).trans (p.isDrawn c)) nofun) (Stage.leave A _))
  obtain ⟨_, _, k⟩ := Stage.step_of A h
  cases i <;> first | rfl | cases k

/-! ## Openings -/

private theorem wires {x : Sec Bits} (hx : Aff p.R x) (len : (x ⟨fun _ => 0, fun _ => 0⟩).length = (x p.s).length) :
    (∀ l ∈ wiresOf x, l.Available P.inputs p.before) ∧ readBits (wiresOf x) p.s = x p.s :=
  ⟨List.forall_mem_map.2 fun j _ => ⟨affine (hx.getD j false).ofBool, readsOnly (hx.getD j false).ofBool⟩,
    List.ext_getElem (by simp [readBits, wiresOf, len]) fun j _ h => by simp [readBits, wiresOf, h]⟩

private theorem opening {i : Instr} {next : Bits → Listing} (o : i.isOpening = true) (ok : i.Allowed P.inputs P.coins p.before)
    (k : ∀ v : Bits, v.length = (readBits i.opens p.s).length → ∀ q : Point P n input coins st drawn true, Extends p.R p.s q.R q.s →
      q.Good (next v) fun o => v = readBits i.opens p.s → Q ⟨v ++ o.opened, fun j => readBits (i.gives j) p.s ++ o.given j⟩) :
    p.Good (.step i next) Q := by
  have inv : Inv P st (p.before ++ [i]) := quiet p.inv (by cases i <;> first | rfl | cases o)
    (fun _ _ h => by cases List.mem_singleton.1 h; cases o) (by simpa [each_cons] using ok)
  have d (c) : .coin c ∈ p.before ++ [i] ↔ .coin c ∈ p.before :=
    List.mem_append.trans (or_iff_left fun h => by cases List.mem_singleton.1 h; cases o)
  have k v h := k v h (p.after _ true inv (fun c => (d c).trans (p.isDrawn c)) fun _ => ⟨i, by simp, o⟩) p.after_extends
  refine ⟨fun _ b => ?_, (k _ rfl).out rfl⟩
  cases b with | step v h b => rw [List.append_cons]; exact (k v (by simpa [readBits] using h)).branch _ b

theorem reveal {x : Sec Bits} {next : Bits → Listing} (hx : Aff p.R x) (len : (x ⟨fun _ => 0, fun _ => 0⟩).length = (x p.s).length)
    (k : ∀ v : Bits, v.length = (x p.s).length → ∀ q : Point P n input coins st drawn true, Extends p.R p.s q.R q.s →
      q.Good (next v) fun o => v = x p.s → Q ⟨v ++ o.opened, o.given⟩) : p.Good (.reveal x next) Q :=
  p.opening rfl ⟨p.inv.checked, (p.wires hx len).1⟩ (by rw [← (p.wires hx len).2] at k; exact k)

theorem give {x : Party → Option (Sec Bits)}
    (hx : ∀ i y, x i = some y → Aff p.R y ∧ (y ⟨fun _ => 0, fun _ => 0⟩).length = (y p.s).length)
    (k : ∀ q : Point P n input coins st drawn true, Extends p.R p.s q.R q.s →
      q.Good L fun o => Q ⟨o.opened, fun i => (x i).elim [] (· p.s) ++ o.given i⟩) :
    p.Good (.step (.give fun i => (x i).map wiresOf) fun _ => L) Q := by
  have w (i) : (∀ l ∈ ((x i).map wiresOf).getD [], l.Available P.inputs p.before) ∧
      readBits (((x i).map wiresOf).getD []) p.s = (x i).elim [] (· p.s) := by
    cases e : x i with
    | none => exact ⟨nofun, rfl⟩
    | some y => exact p.wires (hx i y e).1 (hx i y e).2
  refine p.opening rfl ⟨p.inv.checked, fun i => (w i).1⟩ fun v _ q e => (k q e).imp fun o h e => ?_
  simp only [e, Instr.gives, (w _).2]; exact h

end Faest.Rep3.Point
