import Sylvanite.Spec.Code.Pw.Gate
import Sylvanite.Proof.Impl.Pw.Session
import Sylvanite.Proof.Impl.Pw.Hashing
import Sylvanite.Gen.Pw.Gate
/-! The server's path to an evaluation. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK α β : Type} {I : host.Host η K St SK} (H : HostSpec I)

theorem find_spec {T} (keys : Slice (host.Named T)) (kref : Str) : gate.find keys kref ⦃ o =>
    (keysV keys.val).lookup (sV kref) = o.bind (fun i => keys.val[i.val]?.map (·.key)) ∧
      ∀ i ∈ o, ∃ hi : i.val < keys.length, bV keys.val[i.val].kref = sV kref ⦄ := by
  unfold gate.find gate.find_loop
  refine WP.spec_bind (Pₘ := fun i => (keysV keys.val).lookup (sV kref) = keys.val[i.val]?.map (·.key) ∧
    ∀ hi : i.val < keys.length, bV keys.val[i.val].kref = sV kref) ?_ ?_
  · apply loop.spec_decr_nat (fun i => keys.length - i.val) (fun i => i.val ≤ keys.length ∧
      (keysV keys.val).lookup (sV kref) = (keysV (keys.val.drop i.val)).lookup (sV kref))
    · rintro i ⟨hi, h⟩
      unfold gate.find_loop.body
      dsimp only
      split
      · have hlt : i.val < keys.val.length := by scalar_tac
        step as ⟨n, hn⟩
        step as ⟨b, hb⟩
        rw [List.drop_eq_getElem_cons hlt, ← hn, keysV.eq_1 (n :: _), List.map_cons, namedV, List.lookup_cons] at h
        simp only [sV, deref_val] at hb
        split
        · have e : bV n.kref = sV kref := by simp_all
          simp only [WP.spec_ok]
          exact ⟨by rw [h, e]; simp [hlt, hn], fun _ => hn ▸ e⟩
        · have e : (sV kref == bV n.kref) = false := by
            rw [beq_eq_false_iff_ne]; intro e; simp [hb, sV, bV] at *; simp_all
          step as ⟨j, hj⟩
          exact ⟨by scalar_tac, by rw [h, e, hj]; rfl, by scalar_tac⟩
      · have : keys.val.length ≤ i.val := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨by rw [h, List.drop_of_length_le this]; simp [this, keysV], fun _ => by scalar_tac⟩
    · simp
  · rintro i ⟨h1, h2⟩
    dsimp only
    split <;> simp only [WP.spec_ok]
    · exact ⟨h1, by rintro _ ⟨⟩; exact ⟨by scalar_tac, h2 _⟩⟩
    · have : keys.val.length ≤ i.val := by scalar_tac
      simp [h1, this]

theorem requests_eq (b : Bytes) : requests.all b = (field32 b).bind fun o =>
    if o.2 = [] then .ok [o.1] else (field32 o.2).bind fun p =>
      if p.2 = [] then .ok [o.1, p.1] else .error .malformed := by
  simp only [Parser.all, requests, parser_bind]
  rcases field32 b with _ | ⟨a, r⟩
  · rfl
  · by_cases hr : r = []
    · subst hr; rfl
    · simp only [Except.bind, parser_get, hr, if_false, parser_bind]
      rcases field32 r with _ | ⟨a, r⟩ <;> rfl

theorem requests_spec (kref b : Str) : gate.requests kref b ⦃ r =>
    resV (fun l => asksV l.val) r = some ((requests.all (sV b)).map (·.map (sV kref, ·))) ∧
      ∀ l, r = .Ok l → l.length ≤ 2 ∧ ∀ a ∈ l.val, a.kref.val = kref.val ∧ a.request.length ≤ b.length ⦄ := by
  unfold gate.requests
  rw [requests_eq]
  obtain ⟨r, hr, h1, h2⟩ := WP.spec_imp_exists (field32_spec b)
  rw [hr]
  rcases r with ⟨a, b1⟩ | er
  · simp only [resV_ok, Option.some.injEq] at h1
    obtain ⟨h3, h4⟩ := h2 _ rfl
    simp only [bind_tc_ok, branch_ok, uncurry_apply_pair, ← h1]
    step with to_vec_spec as ⟨v, hv⟩
    step with to_vec_spec as ⟨v1, hv1⟩
    step as ⟨all, ha⟩
    split
    · have hb : b1.val ≠ [] := by intro e; simp_all
      obtain ⟨r, hr, g1, g2⟩ := WP.spec_imp_exists (field32_spec b1)
      rw [hr]
      rcases r with ⟨a1, b2⟩ | er
      · simp only [resV_ok, Option.some.injEq] at g1
        obtain ⟨g3, g4⟩ := g2 _ rfl
        simp only [bind_tc_ok, branch_ok, uncurry_apply_pair]
        step as ⟨r, hr⟩
        by_cases h : b2.val = []
        · simp only [hr, h, if_true, branch_ok, bind_tc_ok]
          step with to_vec_spec as ⟨v2, hv2⟩
          step as ⟨all1, ha1⟩
          have := h3.length_le
          simp [Except.bind, hb, ← g1, h, ha1, ha, asksV, hv, hv1, hv2, bV, sV] at *
          omega
        · simp [hr, h, Except.bind, hb, ← g1, errV]
      · obtain ⟨e, g3, g4⟩ := resV_err_eq g1
        simp [Except.bind, hb, g3, g4]
    · have hb : b1.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
      simp [Except.bind, hb, ha, asksV, hv, hv1, bV, sV] at *
      omega
  · obtain ⟨e, h3, h4⟩ := resV_err_eq h1
    simp [Except.bind, h3, h4]

/-- What the first part of `evaluate` gives for one request. -/
def enterV (sh : Bytes → Option Shape) (keys : List (Key SK)) (t : Bytes) (a : Bytes × Bytes) :
    Except Err (SK × Bytes × Bytes × ℕ) :=
  match keys.lookup a.1, sh a.1 with
  | some sk, some s => if s.minReq ≤ a.2.length ∧ a.2.length ≤ s.maxReq
      then .ok (sk, a.2, hashV num(digestBytes) "seen" [a.1, t, a.2], s.resp) else .error .malformed
  | _, _ => .error .unknownKey

theorem exec_mapM' (f : α → Party K St SK β) (g : α → Except Err β) (h : η)
    (hf : ∀ x, exec H.ans (f x).run h = some (g x, h)) (l : List α) :
    exec H.ans (l.mapM f).run h = some (l.mapM g, h) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, List.mapM_cons, exec_run_bind, hf]
    cases g x
    · rfl
    · simp only [Option.bind_some, exec_run_bind, ih]
      cases l.mapM g <;> rfl

def Entered (keys : List (host.Named SK)) (seen : Bytes → Option Bytes) (p : gate.Ask × gate.Work)
    (x : SK × Bytes × Bytes × ℕ) : Prop :=
  ∃ hi : p.2.key.val < keys.length, x = (keys[p.2.key.val].key, bV p.1.request, bV p.2.id, p.2.len.val) ∧
    p.2.seen.map bV = (seen (bV p.2.id)).filter (·.length = p.2.len.val) ∧ p.2.len.val < 2 ^ 20

@[step] theorem sized_spec (o : Option Buf) (n : Usize) :
    gate.sized o n ⦃ r => r.map bV = (o.map bV).filter (·.length = n.val) ⦄ := by
  unfold gate.sized
  rcases o with _ | v
  · simp
  · by_cases h : v.len = n
    · have : v.val.length = n.val := by scalar_tac
      simp only [h, if_true]; simp [this, Option.filter]
    · have : v.val.length ≠ n.val := by scalar_tac
      simp [h, this, Option.filter]

theorem enter_spec {C : Type} (IC : gate.Cache C) (h : η) (keys) (c : C) (t : Str) (a) (work)
    {seen} (hcache : CacheSpec IC c seen) (ht : Small t.val) (ha : Small a.kref.val ∧ a.request.length < 2 ^ 23)
    (hw : work.length < 2) :
    gate.enter I IC h keys c t a work ⦃ r work' =>
      match enterV H.shape (keysV keys.val) (sV t) (bV a.kref, bV a.request) with
      | .ok x => r = .Ok () ∧ ∃ w, work'.val = work.val ++ [w] ∧ Entered keys.val seen (a, w) x
      | .error e => ∃ er, r = .Err er ∧ errV er = some e ⦄ := by
  obtain ⟨o, ho, h1, h2⟩ := WP.spec_imp_exists (find_spec keys a.kref.deref)
  obtain ⟨s, hs, h3, h4⟩ := WP.spec_imp_exists (H.shapes h a.kref.deref)
  simp only [sV, deref_val] at h1 h2 h3
  unfold gate.enter enterV sylvanite_core.params.DIGEST_BYTES
  simp only [ho, hs, bV, h1, ← h3]
  rcases o with _ | i
  · simp [errV]
  obtain ⟨hi, -⟩ := h2 i rfl
  have hi' : i.val < keys.val.length := hi
  rcases s with _ | s
  · simp [errV, hi']
  have h4 := h4 s rfl
  simp only [bind_tc_ok, need_some, branch_ok, Option.bind_some, List.getElem?_eq_getElem hi', Option.map_some,
    shapeV, bytesV_len]
  by_cases hl : s.min_request.val ≤ a.request.val.length ∧ a.request.val.length ≤ s.max_request.val
  · have e1 : s.min_request ≤ a.request.len := by scalar_tac
    have e2 : a.request.len ≤ s.max_request := by scalar_tac
    simp only [e1, e2, hl, if_true, bind_tc_ok, decide_true, check_true, branch_ok, and_self]
    obtain ⟨ha1, ha2⟩ := ha
    have : a.kref.deref.length < 2 ^ 20 := by simpa using ha1
    have : a.request.deref.length < 2 ^ 23 := by simpa using ha2
    step as ⟨l, hl⟩
    step with frame_spec l "seen" (by rw [hl]; decide) (by simp [hl]) as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    step as ⟨f2, hf2⟩
    step as ⟨f3, hf3⟩
    step with hash_spec f3 _ _ _ num(digestBytes)#usize hf3 (by simp at ha1 ha2 ht ⊢; omega) (by simp) as ⟨id, g1, g2⟩
    refine WP.spec_bind (hcache id.deref) fun o ⟨g3, g4⟩ => ?_
    step as ⟨o', g5⟩
    step as ⟨w, hw⟩
    exact ⟨_, hw, hi', by simp [g1, sV], by simpa [g3, sV] using g5, h4⟩
  · have : (if s.min_request ≤ a.request.len then Result.ok (decide (a.request.len ≤ s.max_request))
        else Result.ok false) = Result.ok false := by
      split
      · congr 1; rw [decide_eq_false_iff_not]; scalar_tac
      · rfl
    simp only [this, hl]
    simp [errV]

theorem plan_spec {C : Type} (IC : gate.Cache C) (h : η) (keys) (c : C) (t : Str) (asks)
    {seen} (hc : CacheSpec IC c seen) (ht : Small t.val) (hn : asks.length ≤ 2)
    (ha : ∀ a ∈ asks.val, Small a.kref.val ∧ a.request.length < 2 ^ 23) :
    gate.plan I IC h keys c t asks ⦃ r =>
      match (asksV asks.val).mapM (enterV H.shape (keysV keys.val) (sV t)) with
      | .ok xs => ∃ work, r = .Ok work ∧ work.length = asks.length ∧
          List.Forall₂ (Entered keys.val seen) (asks.val.zip work.val) xs
      | .error e => ∃ er, r = .Err er ∧ errV er = some e ⦄ := by
  unfold gate.plan gate.plan_loop
  generalize hg : enterV H.shape (keysV keys.val) (sV t) = g
  refine WP.spec_bind (Pₘ := fun (work, st) => match (asksV asks.val).mapM g with
      | .ok xs => st = .Ok () ∧ work.length = asks.length ∧
          List.Forall₂ (Entered keys.val seen) (asks.val.zip work.val) xs
      | .error e => ∃ er, st = .Err er ∧ errV er = some e) ?_ ?_
  · apply loop.spec_decr_nat (fun p => asks.length - p.2.2.val)
      (fun (work, st, i) => i.val ≤ asks.length ∧ match st with
        | .Ok _ => work.length = i.val ∧ ∃ xs, List.Forall₂ (Entered keys.val seen) (asks.val.zip work.val) xs ∧
          (asksV asks.val).mapM g = ((asksV (asks.val.drop i.val)).mapM g).map (xs ++ ·)
        | .Err er => ∃ e, errV er = some e ∧ (asksV asks.val).mapM g = .error e)
    · rintro ⟨work, st, i⟩ ⟨hi, inv⟩
      unfold gate.plan_loop.body
      rcases st with _ | er
      · obtain ⟨h1, xs, h2, h3⟩ := inv
        simp only [is_ok_ok, bind_tc_ok, if_true]
        split
        · have hlt : i.val < asks.val.length := by scalar_tac
          step as ⟨a, hx⟩
          obtain ⟨⟨r, work'⟩, hr, g1⟩ := WP.spec_imp_exists
            (enter_spec H IC h keys c t a work hc ht (ha a (hx ▸ List.getElem_mem hlt)) (by scalar_tac))
          simp only [hr, bind_tc_ok, uncurry_apply_pair]
          step as ⟨j, hj⟩
          rw [List.drop_eq_getElem_cons hlt, ← hx, asksV.eq_1 (a :: _), List.map_cons, List.mapM_cons] at h3
          simp only [WP.uncurry'_pair, hg] at g1
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rcases hga : g (bV a.kref, bV a.request) with e | x <;> rw [hga] at g1 h3
          · obtain ⟨er, rfl, g2⟩ := g1
            exact ⟨e, g2, h3⟩
          · obtain ⟨rfl, w, g2, g3⟩ := g1
            refine ⟨by simp [g2, hj, ← h1], xs ++ [x], ?_, ?_⟩
            · have : asks.val.zip (work.val ++ [w]) = asks.val.zip work.val ++ [(a, w)] := by
                have e : work.val.length = i.val := h1
                conv_lhs => rw [← List.take_append_drop i.val asks.val]
                conv_rhs => rw [← List.take_append_drop i.val asks.val, ← List.append_nil work.val]
                rw [List.zip_append (by simp; omega), List.zip_append (by simp; omega),
                  List.drop_eq_getElem_cons hlt, ← hx]
                simp
              rw [g2, this]
              exact List.rel_append h2 (.cons g3 .nil)
            · rw [h3, hj, asksV]
              rcases List.mapM g (List.map _ (List.drop (i.val + 1) asks.val)) with _ | _
              · rfl
              · simp; rfl
        · have : i.val = asks.val.length := by scalar_tac
          simp only [WP.spec_ok, h3, this, List.drop_length]
          exact ⟨by simp, by scalar_tac, by simpa using h2⟩
      · obtain ⟨e, h1, h2⟩ := inv
        simp [h1, h2]
    · refine ⟨by simp, by simp, [], by simp, ?_⟩
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero]
      cases List.mapM g (asksV asks.val) <;> rfl
  · rintro ⟨work, st⟩ h1
    rcases hm : List.mapM g (asksV asks.val) with e | xs <;> simp only [hm] at h1
    · obtain ⟨er, rfl, h2⟩ := h1
      simp [h2]
    · obtain ⟨rfl, h2⟩ := h1
      simpa using h2

@[step] theorem unseen_spec (work : Slice gate.Work) (hn : work.length ≤ 2) :
    gate.unseen work ⦃ n => n.val = work.val.countP (·.seen.isNone) ⦄ := by
  unfold gate.unseen gate.unseen_loop
  apply loop.spec_decr_nat (fun p => work.length - p.2.val)
    (fun (n, i) => i.val ≤ work.length ∧ n.val = (work.val.take i.val).countP (·.seen.isNone))
  · rintro ⟨n, i⟩ ⟨hi, inv⟩
    unfold gate.unseen_loop.body
    dsimp only at *
    split
    · have hlt : i.val < work.val.length := by scalar_tac
      have := List.countP_le_length (p := fun w : gate.Work => w.seen.isNone) (l := work.val.take i.val)
      simp only [List.length_take] at this
      step as ⟨w, hw⟩
      step as ⟨b, hb⟩
      have hb1 : b.val ≤ 1 := by rw [hb]; exact Bool.toNat_le _
      step as ⟨m, hm⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj, List.take_succ_eq_append_getElem hlt, List.countP_append, hm, inv, hb, ← hw]
      cases h : w.seen <;> simp [h]
    · have : i.val = work.val.length := by scalar_tac
      simpa [this] using inv
  · simp

theorem exec_answers (a : ∀ q : Call K St SK, η → q.Ans × η) (seen t sk req id len ws h) {r : Option Bytes} {h'}
    (e : (r, h') = a (.oprf (.evaluate sk t req)) h) :
    exec a (answers seen t ((sk, req, id, len) :: ws)).run h =
      match (generalizing := false) (seen id).filter (·.length = len), r with
      | some y, _ => (exec a (answers seen t ws).run h).map (Prod.map (Except.map (Prod.map (Option.map (y ++ ·)) (·))) (·))
      | none, none => some (.ok (none, []), h')
      | none, some y => if y.length = len then
          (exec a (answers seen t ws).run h').map (Prod.map (Except.map (Prod.map (Option.map (y ++ ·)) ((id, y) :: ·))) (·))
        else some (.ok (none, [(id, y)]), h') := by
  rw [answers]
  generalize Option.filter _ (seen id) = o
  rcases o with _ | y
  · dsimp only
    rw [exec_run_bind]
    erw [exec_call, ← e]
    rcases r with _ | y
    · rfl
    · by_cases hy : y.length = len <;> simp [hy] <;> rfl
  · exact exec_run_map ..

theorem len_iff (y : Buf) (n : Usize) : y.len = n ↔ (bV y).length = n.val := by
  rw [bV, bytesV_len]; scalar_tac

theorem answers_spec (h : η) (keys) (t : Str) (asks work) {seen xs} (hn : asks.length ≤ 2)
    (hl : work.length = asks.length) (hx : List.Forall₂ (Entered keys.val seen) (asks.val.zip work.val) xs) :
    gate.answers I h keys t asks work ⦃ r h' =>
      exec H.ans (answers seen (sV t) xs).run h = some (.ok (r.1.map bV, entriesV r.2.val), h') ∧
        r.2.length ≤ 2 ∧ ∀ v ∈ r.1, v.length < 2 ^ 21 ⦄ := by
  have hxl : xs.length = work.val.length := by
    rw [← hx.length_eq, List.length_zip]; simp at hl; omega
  unfold gate.answers gate.answers_loop
  refine WP.spec_bind (Pₘ := fun (h', all, fresh, ok) => exec H.ans (answers seen (sV t) xs).run h =
    some (.ok (if ok then some (bV all) else none, entriesV fresh.val), h') ∧ fresh.length ≤ 2 ∧ all.length < 2 ^ 21) ?_ ?_
  · apply loop.spec_decr_nat (fun p => work.length - p.2.2.2.2.val)
      (fun (h', all, fresh, ok, i) => i.val ≤ work.length ∧ fresh.length ≤ i.val ∧
        all.length ≤ i.val * (2 ^ 20 - 1) ∧ exec H.ans (answers seen (sV t) xs).run h =
          if ok then (exec H.ans (answers seen (sV t) (xs.drop i.val)).run h').map
            (Prod.map (Except.map (Prod.map (Option.map (bV all ++ ·)) (entriesV fresh.val ++ ·))) (·))
          else some (.ok (none, entriesV fresh.val), h'))
    · rintro ⟨h', all, fresh, ok, i⟩ ⟨hi, h1, h2, h3⟩
      unfold gate.answers_loop.body
      dsimp only at *
      cases ok
      · simp only [Bool.false_eq_true, if_false, WP.spec_ok] at h3 ⊢
        exact ⟨h3, by omega, by omega⟩
      simp only [if_true] at h3 ⊢
      split
      · have hlt : i.val < work.val.length := by scalar_tac
        have hlt' : i.val < asks.val.length := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨w, hw⟩
        obtain ⟨hk, e1, e2, e3⟩ : Entered keys.val seen (a, w) xs[i.val] := by
          have := List.Forall₂.get hx (i := i.val) (by simp; omega) (by omega)
          simpa [ha, hw] using this
        dsimp only at hk e1 e2 e3
        obtain ⟨⟨r, h''⟩, hr, g1⟩ := WP.spec_imp_exists (H.evaluate h' keys.val[w.key.val].key t a.request.deref)
        rw [WP.uncurry'_pair, show sV a.request.deref = bV a.request by simp [sV]] at g1
        rw [List.drop_eq_getElem_cons (by omega), e1, exec_answers _ _ _ _ _ _ _ _ _ g1, ← e2] at h3
        have assoc {A B : Type} (x : Option (Except Err A × η)) (f g : A → B) (e : ∀ a, f a = g a) :
            x.map (Prod.map (Except.map f) (·)) = x.map (Prod.map (Except.map g) (·)) := by rw [funext e]
        have comp {A B D : Type} (x : Option (Except Err A × η)) (f : B → D) (g : A → B) :
            (x.map (Prod.map (Except.map g) (·))).map (Prod.map (Except.map f) (·)) =
              x.map (Prod.map (Except.map (f ∘ g)) (·)) := by
          rcases x with _ | ⟨_ | _, _⟩ <;> rfl
        unfold gate.answer
        rcases hs : w.seen with _ | y
        · simp only [hs, Option.map_none] at h3
          simp only [bind_assoc]
          step as ⟨n, hn'⟩
          simp only [hn', hr, bind_tc_ok, uncurry_apply_pair]
          rcases r with _ | y
          · simp only [bind_tc_ok, uncurry_apply_pair]
            step as ⟨j, hj⟩
            have : i.val * (2 ^ 20 - 1) ≤ j.val * (2 ^ 20 - 1) := Nat.mul_le_mul_right _ (by omega)
            exact ⟨by scalar_tac, by omega, h2.trans this, by simpa using h3, by scalar_tac⟩
          · by_cases hy : y.len = w.len
            · have hy' := (len_iff y w.len).1 hy
              simp only [hy, if_true, bind_assoc]
              step with extend_spec all y.deref (by have := usize_big; simp at hy' h2 hn ⊢; omega) as ⟨all1, ha1⟩
              step as ⟨v, hv⟩
              step as ⟨f1, hf⟩
              step as ⟨j, hj⟩
              refine ⟨by scalar_tac, by simp [hf, hj]; omega, by simp [ha1, hj] at hy' h2 ⊢; omega, ?_, by scalar_tac⟩
              simp only [Option.map_some, hy', if_true] at h3
              rw [h3, comp, hj]
              apply assoc
              rintro ⟨_ | _, _⟩ <;> simp [bV, ha1, hf, hv, entriesV]
            · have hy' := (len_iff y w.len).not.1 hy
              simp only [hy, if_false, bind_tc_ok, uncurry_apply_pair, bind_assoc]
              step as ⟨v, hv⟩
              step as ⟨f1, hf⟩
              step as ⟨j, hj⟩
              refine ⟨by scalar_tac, by simp [hf, hj]; omega, h2.trans (Nat.mul_le_mul_right _ (by omega)), ?_, by scalar_tac⟩
              simp only [Option.map_some, hy', if_false] at h3
              simp [h3, hf, hv, entriesV]
        · have hy : y.val.length = w.len.val := by
            rw [hs] at e2
            have := (Option.filter_eq_some_iff.1 e2.symm).2
            simpa using this
          simp only [bind_assoc]
          step with extend_spec all y.deref (by have := usize_big; simp at h2 hn ⊢; omega) as ⟨all1, ha1⟩
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, by omega, by simp [ha1, hj] at h2 ⊢; omega, ?_, by scalar_tac⟩
          simp only [hs, Option.map_some] at h3
          rw [h3, comp, hj]
          apply assoc
          rintro ⟨_ | _, _⟩ <;> simp [bV, ha1]
      · have : i.val = xs.length := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨by simpa [this, answers] using h3, by omega, by omega⟩
    · refine ⟨by simp, by simp, by simp, ?_⟩
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero, if_true]
      rcases exec H.ans (answers seen (sV t) xs).run h with _ | ⟨_ | ⟨_ | _, _⟩, _⟩ <;> rfl
  · rintro ⟨h', all, fresh, ok⟩ ⟨h1, h2, h3⟩
    cases ok <;> simp_all

theorem gspend_spec {B : Type} (J : gate.Budget B) (b : B) {of : B → β → Prop} {budget}
    (hb : BudgetSpec H J of budget) {s} (hs : of b s) (n : U64) (hn : n.val ≤ 2) (c : Bool) :
    gate.spend J b n c ⦃ r b' => ∃ e,
      (∀ h, exec H.ans (if 0 < n.val then budget n.val c s else pure s).run h = some (e, h)) ∧
      resV id r = some (e.map fun _ => ()) ∧ ∀ s', e = .ok s' → of b' (if c then s' else s) ⦄ := by
  unfold gate.spend
  split
  · have : 0 < n.val := by scalar_tac
    simpa only [this, if_true] using hb b s n c hs this hn
  · have : ¬ 0 < n.val := by scalar_tac
    simp only [this, if_false, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨.ok s, fun _ => rfl, rfl, by rintro _ ⟨⟩; simpa using hs⟩

theorem evaluate_spec' {C B : Type} (IC : gate.Cache C) (J : gate.Budget B) (h : η) (keys) (c : C) (t : Str) (asks)
    (b : B) {seen} (hc : CacheSpec IC c seen) {of : B → β → Prop} {budget} (hb : BudgetSpec H J of budget) {s}
    (hs : of b s) (ht : Small t.val) (hn : asks.length ≤ 2) (ha : ∀ a ∈ asks.val, Small a.kref.val ∧ a.request.length < 2 ^ 23) :
    gate.evaluate I IC J h keys c t asks b ⦃ r h' b' => ∃ e,
      exec H.ans (evaluate H.shape (keysV keys.val) seen (sV t) (asksV asks.val) budget s).run h = some (e, h') ∧
      resV (fun o => (o.1.map bV, entriesV o.2.val)) r = some (e.map fun o => (o.1, o.2.1)) ∧
      (∀ o, e = .ok o → of b' o.2.2) ∧ ∀ o, r = .Ok o → ∀ v ∈ o.1, v.length < 2 ^ 21 ⦄ := by
  obtain ⟨r, hr, h1⟩ := WP.spec_imp_exists (plan_spec H IC h keys c t asks hc ht hn ha)
  unfold gate.evaluate evaluate
  rw [hr, exec_run_bind, exec_mapM' H _ (enterV H.shape (keysV keys.val) (sV t)) h fun a => by
    unfold enterV
    rcases (keysV keys.val).lookup a.1 with _ | sk
    · simp
    rcases H.shape a.1 with _ | s
    · simp
    by_cases hl : s.minReq ≤ a.2.length ∧ a.2.length ≤ s.maxReq <;> simp [hl]]
  rcases hm : List.mapM (enterV H.shape (keysV keys.val) (sV t)) (asksV asks.val) with e | xs <;> simp only [hm] at h1
  · obtain ⟨er, rfl, h2⟩ := h1
    simp [h2]
  obtain ⟨work, rfl, h2, h3⟩ := h1
  simp only [bind_tc_ok, branch_ok, Option.bind_some]
  refine WP.spec_bind (unseen_spec work.deref (by simp at h2 hn ⊢; omega)) fun n hn' => ?_
  have e1 : (xs.countP fun w => ((seen w.2.2.1).filter (·.length = w.2.2.2)).isNone) = n.val := by
    have : work.val = (asks.val.zip work.val).map Prod.snd := (List.map_snd_zip (by simp at h2; omega)).symm
    rw [hn', deref_val, this, List.countP_map]
    clear hm this
    generalize asks.val.zip work.val = l at h3
    induction h3 with
    | nil => rfl
    | cons p _ ih => obtain ⟨_, rfl, e, -⟩ := p; simp only [List.countP_cons, ih, ← e]; simp
  have hn2 : n.val ≤ 2 := by
    have := List.countP_le_length (p := fun w : gate.Work => w.seen.isNone) (l := work.val)
    simp at hn' h2; scalar_tac
  obtain ⟨⟨r1, b1⟩, hr1, x1, g1, g2, g3⟩ := WP.spec_imp_exists (gspend_spec H J b hb hs n hn2 false)
  have k1 (p : Unit → Party K St SK (Option Bytes × List (Bytes × Bytes) × β)) :
      exec H.ans (if 0 < n.val then discard (budget n.val false s) >>= p else p ()).run h =
        match (generalizing := false) x1 with | .ok _ => exec H.ans (p ()).run h | .error e => some (.error e, h) := by
    have := g1 h
    split <;> rename_i hz <;> simp only [hz, if_true, if_false] at this
    · rw [exec_run_bind]
      erw [exec_run_map, this]
      cases x1 <;> rfl
    · cases this; rfl
  simp only [e1, hr1, bind_tc_ok, uncurry_apply_pair]
  erw [k1]
  rcases r1 with _ | er
  swap
  · obtain ⟨e', g4, g5⟩ := resV_err_eq g2
    rcases x1 with _ | _ <;> simp at g5
    simp [g4, g5]
  rcases x1 with _ | s1 <;> simp at g2
  obtain ⟨⟨⟨out, fresh⟩, h'⟩, hr2, f1, f2, f3⟩ :=
    WP.spec_imp_exists (answers_spec H h keys t asks work.deref hn (by simpa using h2) (by simpa using h3))
  simp only [branch_ok, bind_tc_ok, hr2, uncurry_apply_pair, exec_run_bind, f1, Option.bind_some]
  step as ⟨m, hm⟩
  have hm' : m.val = fresh.val.length := by rw [hm]; simp
  obtain ⟨⟨r2, b2⟩, hr3, x2, j1, j2, j3⟩ :=
    WP.spec_imp_exists (gspend_spec H J b1 hb (s := s) (g3 _ rfl) m (by simp at f2; omega) true)
  have k2 : exec H.ans (if entriesV fresh.val = [] then pure s else budget (entriesV fresh.val).length true s).run h' =
      some (x2, h') := by
    rw [← j1 h', hm']
    cases fresh.val <;> simp [entriesV]
  simp only [hr3, bind_tc_ok, uncurry_apply_pair]
  have k3 (p : β → Party K St SK (Option Bytes × List (Bytes × Bytes) × β)) :
      exec H.ans (if entriesV fresh.val = [] then pure s >>= p else budget (entriesV fresh.val).length true s >>= p).run h' =
        match (generalizing := false) x2 with | .ok x => exec H.ans (p x).run h' | .error e => some (.error e, h') := by
    rw [← apply_ite (· >>= p), exec_run_bind, k2]; cases x2 <;> rfl
  erw [k3]
  rcases r2 with _ | er
  · rcases x2 with _ | s2 <;> simp at j2
    simpa using ⟨j3 _ rfl, f3⟩
  · obtain ⟨e', g4, g5⟩ := resV_err_eq j2
    rcases x2 with _ | _ <;> simp at g5
    simp [g4, g5]

end Sylvanite.Impl.Pw
