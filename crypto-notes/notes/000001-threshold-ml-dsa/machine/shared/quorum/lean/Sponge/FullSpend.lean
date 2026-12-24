import Sponge.FullSpendB
import Sponge.SpendLang
/-! A static bound on the calls of the permutation, for programs in which ML-KEM asks oracles. -/
namespace Threshold.Sponge.Full
open Skel Lang Processor KCode.Ora

def shaCost (Γ : Sizes) (h : Head) : Expr → Option Nat → List Expr → List Slice → Option (Nat × Nat)
  | .lit 0, none, [.lit r, .lit d], [o, a, b] => if h.params.map (·.w) = [.u8, .u8, .u8] then
    (o.bound Γ).bind fun lo => (a.bound Γ).bind fun la => (b.bound Γ).map fun lb => (kd r d (la + lb) lo, 0) else none
  | _, _, _, _ => none
def small (x : Nat × Nat) : Bool := x.1 + x.2 * (2 ^ 31 / 136) ≤ 2 ^ 26
/-- As spent, for asks c, if each hash call needs 2^26 calls at most. -/
def spent5 : Sizes → Stmt → Option (Nat × Nat)
  | Γ, .seq a b => (spent5 Γ a).bind fun x => (spent5 Γ b).map fun y => (x.1 + y.1, x.2 + y.2)
  | Γ, .ite _ a b => (spent5 Γ a).bind fun x => (spent5 Γ b).map fun y => (max x.1 y.1, max x.2 y.2)
  | Γ, .for _ lo hi body => (spent5 Γ body).bind fun x => (times lo hi x.1).bind fun u => (times lo hi x.2).map (u, ·)
  | Γ, .call h body res y args arrs =>
    if h.name = "kem_sha" then (shaCost Γ h res y args arrs).filter small else spent5 (h.sizes (arrs.map (·.bound Γ))) body
  | Γ, .xof d dst parts => (spent Γ (.xof d dst parts)).filter small
  | _, _ => some (0, 0)
theorem vals_lt {h : Head} {sc : List Nat} {s : Lang.St} (ht : Typed h s) : ∀ (es : List Expr) (vars : List Var) (vs : List Nat),
    es.length ≤ vars.length → (∀ z ∈ es.zip vars, z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) → es.map (·.eval s) = vs.map some →
    ∀ j d, vs.getD j 0 < (vars.getD j d).w.lim
  | [], _, [], _, _, _, _, _ => lim_pos _
  | _ :: _, [], _, hl, _, _, _, _ => nomatch hl
  | e :: es, v :: vars, x :: xs, hl, hx, he, j, d => by
    have h1 := hx (e, v) (List.mem_cons_self ..)
    have he := List.cons.inj he
    cases j with
    | zero => exact Nat.lt_of_lt_of_le (Expr.eval_lt ht h1.1 he.1) (narrower_ok h1.2)
    | succ j => exact vals_lt ht es vars xs (Nat.le_of_succ_le_succ hl) (fun z hz => hx z (List.mem_cons_of_mem _ hz)) he.2 j d

variable {O : Oracle} {L : Nat}
def Both (L : Nat) (h : Head) (Γ : Sizes) (s : Lang.St) : Prop := Typed h s ∧ Sz L Γ s
def Low (L : Nat) (p : XQ) : Prop := Five.Fit p ∧ (L ≤ 2 ^ 31 → calls5 p ≤ 2 ^ 26)
theorem low_of {x} (k : small x = true) (p) (f : Five.Fit p) (c : calls5 p ≤ x.1 + x.2 * (L / 136)) : Low L p := ⟨f, fun l =>
  Nat.le_trans c (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_le_div_right l)) _) (of_decide_eq_true k))⟩
theorem sha_call {h g : Head} {sc : List Nat} {Γ s res y args arrs x} (ht : Both L h Γ s) (hn : shaCost Γ g res y args arrs = some x)
    (h5 : ∀ z ∈ arrs.zip g.params, z.1.wf h sc z.2.w z.2.out = .ok ()) :
    Pays O (x.1 + x.2 * (L / 136)) (exec askP emitP (.call kem_sha.head kem_sha.body res y args arrs) s) (Both L h Γ) := by
  unfold shaCost at hn
  split at hn
  case h_2 => cases hn
  rename_i r d o a b
  split at hn
  case isFalse => cases hn
  rename_i hp
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
  obtain ⟨lo, e0, la, e1, lb, e2, rfl⟩ := hn
  generalize g.params = ps at h5 hp
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> try (simp at hp; done)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  have w0 := (slice_ok (h5 (o, p0) (by simp))).2.2.trans hp.1
  have w1 := (slice_ok (h5 (a, p1) (by simp))).2.2.trans hp.2.1
  have w2 := (slice_ok (h5 (b, p2) (by simp))).2.2.trans hp.2.2
  refine (pay5 O).opt.bind0 (z_values s _) fun vs ev => (pay5 O).opt.bind0 (z_regions s _) fun rs er => ?_
  match vs, rs, ev, er with
  | [_, _], [r0, r1, r2], ev, er =>
  cases ev
  have b0 : ∀ {x r}, Reg s x r → (h.arr x.a).w = .u8 → Bnd (s.read r) 256 := fun {_ r} k w => by have := ht.1.read r; rw [k.1, w] at this; exact this
  have l0 := er.1.le ht.2
  have l1 := er.2.1.le ht.2
  have l2 := er.2.2.1.le ht.2
  rw [e0] at l0; rw [e1] at l1; rw [e2] at l2
  refine (pay5 O).opt.bind0 (z_check _) fun _ _ => (pay5 O).opt.mono ((pay5 O).opt.bind (b := 0)
    (sha_pays r d (b0 er.1 w0) (b0 er.2.1 w1) (b0 er.2.2.1 w2)) fun u hu => (pay5 O).opt.bind0 (z_value _ _) fun _ _ =>
      (pay5 O).opt.pure (P := Both L h Γ) ⟨ht.1.write (r := r0) (by rw [er.1.1, w0]; exact hu 0 (by decide)), ht.2.write r0 _⟩) ?_ fun _ k => k
  exact Nat.le_trans (kd_mono r d (Nat.add_le_add (Nat.le_trans size_slice_le l1) (Nat.le_trans size_slice_le l2))
    (Nat.le_trans size_slice_le l0)) (Nat.le_add_right ..)

theorem exec5 (c : Stmt) : ∀ {h : Head} {top : Bool} {ix sc sc' : List Nat} {s : Lang.St} {Γ : Sizes} {x : Nat × Nat},
    c.wf h top ix sc = .ok sc' → spent5 Γ c = some x → Both L h Γ s →
    PaysBy (Low L) O (x.1 + x.2 * (L / 136)) (exec askP emitP (asks c) s) (Both L h Γ) := by
  have zero : ∀ {y : OptionT (StateT Events Orc) Lang.St} {P n}, PaysBy (Low L) O 0 y P → PaysBy (Low L) O n y P :=
    fun h => (payBy (Low L) O).opt.mono h (Nat.zero_le _) fun _ h => h
  induction c with
  | skip => intro _ _ _ _ _ _ _ _ _ _ ht; exact zero ((payBy (Low L) O).opt.pure ht)
  | stop => intro _ _ _ _ _ _ _ _ _ _ _; exact zero (payBy (Low L) O).fail
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ _ hc hn ht
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    simp only [spent5, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    exact (payBy (Low L) O).opt.mono ((payBy (Low L) O).opt.bind (iha h1 hx ht) fun _ e => ihb h2 hy e) (by simp only [Nat.add_mul]; omega) fun _ h => h
  | set x e =>
    intro _ _ _ _ _ _ _ _ hc _ ht
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    exact zero ((payBy (Low L) O).opt.bind0 (z_value _ _) fun v e => (payBy (Low L) O).opt.pure
      ⟨ht.1.set (Nat.lt_of_lt_of_le (Expr.eval_lt ht.1 h1 e) (assign_ok h2).1), ht.2⟩)
  | reveal x e =>
    intro _ _ _ _ _ _ _ _ hc _ ht
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    exact zero ((payBy (Low L) O).opt.bind0 (z_value _ _) fun v e => (payBy (Low L) O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => (payBy (Low L) O).opt.pure
      ⟨ht.1.set (Nat.lt_of_lt_of_le (Expr.eval_lt ht.1 h1 e) (assign_ok h2).1), ht.2⟩)
  | put x i e =>
    intro h _ _ _ _ s _ _ hc _ ht
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, -⟩ := hc
    exact zero ((payBy (Low L) O).opt.bind0 (z_shown _ _) fun j _ => (payBy (Low L) O).opt.bind0 (z_value _ _) fun v e => (payBy (Low L) O).opt.bind0 (z_check _) fun _ _ =>
      (payBy (Low L) O).opt.pure ⟨ht.1.change (fun _ => size_wr)
        (Bnd.wr (ht.1.arr x) (Nat.lt_of_lt_of_le (Expr.eval_lt ht.1 (slice_ok h1).2.1 e) (narrower_ok h2))), ht.2.change _ _ fun _ => size_wr⟩)
  | ite c a b iha ihb =>
    intro h _ _ _ _ s _ _ hc hn ht
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨-, _, h2, _, h3, -⟩ := hc
    simp only [spent5, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    refine (payBy (Low L) O).opt.bind0 (z_shown _ _) fun v _ => ?_
    split
    · exact (payBy (Low L) O).opt.mono (ihb h3 hy ht) (Nat.add_le_add (Nat.le_max_right ..) (Nat.mul_le_mul_right _ (Nat.le_max_right ..))) fun _ h => h
    · exact (payBy (Low L) O).opt.mono (iha h2 hx ht) (Nat.add_le_add (Nat.le_max_left ..) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))) fun _ h => h
  | «for» i lo hi x ih =>
    intro h _ _ sc _ s _ _ hc hn ht
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨h1, h2, h3, _, h4, -⟩ := hc
    simp only [spent5, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨y, hy, u, hu, v, hv, rfl⟩ := hn
    refine (payBy (Low L) O).opt.bind0 (z_shown _ _) fun l e1 => (payBy (Low L) O).opt.bind0 (z_shown _ _) fun k e2 => ?_
    have a := times_le hu e1 e2
    have b := Nat.mul_le_mul_right (L / 136) (times_le hv e1 e2)
    have e1 := Nat.lt_of_lt_of_le (Expr.eval_lt ht.1 h1 e1) (lim_le_64 _)
    have e2 := Nat.lt_of_lt_of_le (Expr.eval_lt ht.1 h2 e2) (lim_le_64 _)
    refine (payBy (Low L) O).opt.mono (z_loop (B := W.u64.lim) (fun k _ hk e => ih h4 hy ⟨e.1.set (h3.2 ▸ hk), e.2⟩) _ _ (by omega) ht) ?_ fun _ h => h
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add a b
  | call g body res x args arrs ih =>
    intro h top ix sc sc' s Γ z hc hn ht
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hg, sg, h1, h2, h3, h4, h5, h6⟩ := hc
    have h4 := forIn_ok (P := fun z : Expr × Var => z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) (fun z r e => by
      simp only [bind_ok, pure_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1, e.2.1⟩) h4
    have h5 := forIn_ok (P := fun z : Slice × Arr => z.1.wf h sc z.2.w z.2.out = .ok ()) (fun z r e => by
      simp only [bind_ok, pure_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1⟩) h5
    rw [spent5] at hn
    rw [asks]
    by_cases nm : g.name = "kem_sha"
    · rw [if_pos nm] at hn ⊢; exact (sha_call ht (Option.filter_eq_some_iff.1 hn).1 h5).to (low_of (Option.filter_eq_some_iff.1 hn).2)
    rw [if_neg nm] at hn ⊢
    have hn' : g.nargs ≤ g.vars.length := by
      simp only [Head.wf, bind_ok, exists_unit, need_ok, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.2
    refine (payBy (Low L) O).opt.bind0 (z_values s args) fun vs e1 => (payBy (Low L) O).opt.bind0 (z_regions s arrs) fun rs er => ?_
    have e1 := vals_lt ht.1 args g.vars vs (by omega) h4 e1
    obtain ⟨e2, e3⟩ := er.all
    have hw : ∀ z ∈ (rs.map (·.a)).zip g.params, (h.arr z.1).w = z.2.w := fun z hz => by
      rw [e2, List.zip_map_left] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact (slice_ok (h5 y hy)).2.2
    refine (payBy (Low L) O).opt.bind0 (z_check _) fun _ hf => ?_
    have hsz : (rs.map s.read).map (·.size) = rs.map (·.len) := by
      rw [List.map_map]; exact List.map_congr_left fun r hr => size_slice (e3 r hr)
    have hF : Typed g (g.frame vs (rs.map s.read)) := by
      refine Typed.frame hg e1 (hsz ▸ hf) (fun j p hp => ?_) fun a ha => ?_
      · cases hr : rs[j]? with
        | none => rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr]; exact Bnd.of_lt (lim_pos _) fun _ hi => absurd hi (Nat.not_lt_zero _)
        | some r =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr, ← hw (r.a, p) (List.mem_of_getElem? (i := j) (by
            simp [List.getElem?_zip_eq_some, hr, hp]))]
          exact ht.1.read r
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
        have := e3 r hr; have := ht.1.len r.a; have : (s.read r).size ≤ r.len := size_slice_le; omega
    refine (payBy (Low L) O).opt.bind (b := 0) (ih h1 hn ⟨hF, Sz.frame (er.und ht.2) g vs⟩) fun u e =>
      (payBy (Low L) O).opt.bind0 (z_value _ _) fun v ev => (payBy (Low L) O).opt.pure ?_
    have hb : Typed h (back u 0 g.params rs s) := Typed.back 0 _ rs ht.1 (fun k p hp => by
      have := e.1.arr k
      rwa [show g.arr k = p by simp [Head.arr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1, hp], ← Nat.zero_add k] at this) hw
    cases x with
    | none => exact ⟨hb, ht.2.back _ _ _ _⟩
    | some x => exact ⟨hb.set (Nat.lt_of_lt_of_le (Expr.eval_lt e.1 h2 ev) (assign_ok h6).1), ht.2.back _ _ _ _⟩
  | xof d dst parts =>
    intro h _ _ sc _ s Γ _ hc hn ht
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, -⟩ := hc
    have h2 := fun y hy => slice_ok (forM_ok h2 y hy)
    simp only [spent5, spent, Option.filter_eq_some_iff, Option.bind_eq_some_iff] at hn
    obtain ⟨⟨k, hk, hn⟩, sm⟩ := hn
    split at hn
    case isFalse => cases hn
    rename_i sh
    cases hn
    refine Pays.to (low_of sm) (z_xof fun rs r er e2 => ?_)
    obtain ⟨e1, e3⟩ := er.all
    have hrs := er.sum ht.2
    have hr := e2.le ht.2
    rw [hk] at hr
    have sh : d = .shake128 → (rs.map (·.len)).sum < 168 := fun z => by have := sh z; rw [this.1] at hrs; omega
    have ln := length_read e3
    refine ⟨⟨fun b hb => ?_, fun z => .inl (ln ▸ sh z)⟩, fun l n m _ => ?_, ?_, fun y e =>
      ⟨ht.1.write (by rw [e2.1, (slice_ok h1).2.2]; exact Bnd.toArray (by decide) e), ht.2.write _ _⟩⟩
    · obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨z, hz, e⟩ := List.mem_map.1 (e1 ▸ List.mem_map_of_mem (f := Region.a) hq)
      have := ht.1.read q
      rw [← e, (h2 z hz).2.2] at this
      exact this.mem hb
    · cases List.mem_singleton.1 m; exact sh rfl
    · refine .inr ?_
      rw [calls_plain fun z => ln ▸ sh z]
      exact Nat.le_trans (calls_hash ..) (Nat.le_trans (hashCost_mono d (ln ▸ hrs) hr) (hashCost_open ..))
  | reveals y z =>
    intro h _ _ sc _ s _ _ hc _ ht
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, -⟩ := hc
    exact zero ((payBy (Low L) O).opt.bind0 (z_region s y) fun r e1 => (payBy (Low L) O).opt.bind0 (z_region s z) fun r' e2 =>
      (payBy (Low L) O).opt.bind0 (z_check _) fun _ _ => (payBy (Low L) O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => (payBy (Low L) O).opt.pure
        ⟨ht.1.write (by rw [e1.1, (slice_ok h1).2.2, ← (slice_ok h2).2.2, ← e2.1]; exact ht.1.read r'), ht.2.write _ _⟩)
  | commit y z x =>
    intro h _ _ sc _ s _ _ hc _ ht
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨h1, h2, -⟩ := hc
    exact zero ((payBy (Low L) O).opt.bind0 (z_region s y) fun r e1 => (payBy (Low L) O).opt.bind0 (z_region s z) fun r' e2 =>
      (payBy (Low L) O).opt.bind0 (z_check _) fun _ _ => (payBy (Low L) O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => (payBy (Low L) O).opt.pure
        ⟨ht.1.write (by rw [e1.1, (slice_ok h1).2.2, ← (slice_ok h2).2.2, ← e2.1]; exact ht.1.read r'), ht.2.write _ _⟩)
  | reply y z =>
    intro h _ _ sc _ s _ _ _ _ ht
    exact zero ((payBy (Low L) O).opt.bind0 (z_region s y) fun _ _ => (payBy (Low L) O).opt.bind0 (z_region s z) fun _ _ =>
      (payBy (Low L) O).opt.bind0 (z_emit (few_one nofun)) fun _ _ => (payBy (Low L) O).opt.pure ht)

/-- The entry p with the body asks p.body. -/
theorem events5 {p : Proc} {ins : List Bytes} (h : Formed p) (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ IsBytes b) (O : Oracle) {Γ : Sizes} {x y L : Nat}
    (hs : spent5 (p.head.sizes Γ) p.body = some (x, y)) (hl : Γ.length = ins.length)
    (hΓ : ∀ j b, ins[j]? = some b → b.length ≤ (Γ.getD j none).getD L) :
    Yields O (fun t v => Few t ∧ Cov v (x + y * (L / 136)) ∧ ∀ q ∈ v, Low L q) (Proc.events { p with body := asks p.body } ins) [] := by
  obtain ⟨h1, h2, -, sc, h3⟩ := h
  have k : (payBy (Low L) O).G (x + y * (L / 136)) (Proc.run askP emitP { p with body := asks p.body } ins) fun _ => True := by
    suffices z : PaysBy (Low L) O (x + y * (L / 136)) (check emitP (p.head.fits 0 (ins.map (·.length))) >>= fun _ =>
        exec askP emitP (asks p.body) (p.head.frame [] (ins.map (·.toArray)))) (Both L p.head (p.head.sizes Γ)) from
      (payBy (Low L) O).bind (b := 0) (P := fun o => ∀ v, o = some v → Both L p.head (p.head.sizes Γ) v) z fun _ _ => (payBy (Low L) O).pure trivial
    refine (payBy (Low L) O).opt.bind0 (z_check _) fun _ hf => exec5 p.body h3 hs ⟨?_, Sz.frame (und_ins hl hΓ) _ _⟩
    refine Typed.frame h1 (fun _ _ => lim_pos _) (by simpa [Function.comp_def] using hf) (fun j a ha => ?_) fun a ha => ?_
    · rw [h2 a (List.mem_of_getElem? ha), List.getD_eq_getElem?_getD, List.getElem?_map]
      cases e : ins[j]? with
      | none => exact Bnd.of_lt (by decide) fun _ hi => absurd hi (Nat.not_lt_zero _)
      | some b => exact Bnd.toArray (by decide) (hi b (List.mem_of_getElem? e)).2
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (hi b hb).1
  refine Yields.bind (k [] []) fun r v ⟨_, u, w, a1, a2, a3⟩ => ?_
  rw [List.nil_append] at a1
  rw [List.append_nil] at a2
  subst a1 a2
  exact a3
end Threshold.Sponge.Full
