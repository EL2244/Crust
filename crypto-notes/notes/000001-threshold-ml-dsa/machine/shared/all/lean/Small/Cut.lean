import Small.CutA
/-! A call without fault is a run in the sense of Big, with the events up to the first commit that fails. -/
namespace Small
open Threshold Threshold.Processor
open Lang
variable {O : Oracle} {dur : Nat → Bool}

theorem then_cut {t t1 : Events} {r r1 : Option St} {Q : St → Nat → Events → End → Prop} (k : Nat)
    (h : match r1 with
      | none => t = t1 ∧ r = none
      | some a => ∃ t2, (∀ k, Q a k (upTo dur [] k t2) (fin dur k t2 r)) ∧ t = t1 ++ t2) :
    Then (upTo dur [] k t1) (fin dur k t1 r1) Q (upTo dur [] k t) (fin dur k t r) := by
  cases r1 with
  | none =>
    obtain ⟨rfl, rfl⟩ := h
    have : ∀ t, fin dur k t none = none := fun t => by simp [fin]
    rw [this]; exact ⟨rfl, rfl⟩
  | some a =>
    obtain ⟨t2, q, rfl⟩ := h
    obtain ⟨x, y, z⟩ := cut_append (dur := dur) t1 t2 k
    by_cases p : passes dur k t1 = true
    · have e : fin dur k (t1 ++ t2) r = fin dur (k + commits t1) t2 r := by simp only [fin, x, y, p, Bool.true_and, Nat.add_assoc]
      have e' : fin dur k t1 (some a) = some (a, k + commits t1) := by simp [fin, p]
      rw [e, e', z, if_pos p, upTo_passes p]
      exact ⟨_, q _, rfl⟩
    · have e : fin dur k (t1 ++ t2) r = none := by simp [fin, y, p]
      have e' : fin dur k t1 (some a) = none := by simp [fin, p]
      rw [e, e', z, if_neg p]
      exact ⟨rfl, rfl⟩
theorem regs_snoc {s : St} {y : Slice} {q : Region} {t2 : Events} (h2 : Reg s y q t2) (ys : List Slice) : ∀ {rs t1}, Regs s ys rs t1 →
    Regs s (ys ++ [y]) (rs ++ [q]) (t1 ++ t2) ∧ rs.length = ys.length := by
  induction ys with
  | nil => rintro _ _ ⟨rfl, rfl⟩; exact ⟨⟨q, [], t2, [], h2, ⟨rfl, rfl⟩, rfl, (List.append_nil _).symm⟩, rfl⟩
  | cons z ys ih =>
    rintro _ _ ⟨r, rs, a, b, p, k, rfl, rfl⟩
    exact ⟨⟨r, rs ++ [q], a, b ++ t2, p, (ih k).1, rfl, List.append_assoc ..⟩, congrArg (· + 1) (ih k).2⟩

theorem hexec_call (g : Head) (body : Stmt) (res : Expr) (x : Option Nat) (args : List Expr) (arrs : List Slice) (ρ : Places) (s : St) :
    hexec (askO O) keepAll (.call g body res x args arrs) ρ s =
      (args.mapM (value keepAll (ρ.view s)) >>= fun vs => arrs.mapM (region keepAll (ρ.view s)) >>= fun rs =>
        check keepAll (g.fits vs.length (rs.map (·.len))) >>= fun _ =>
          hexec (askO O) keepAll body (inner g (rs.map ρ.ptr) s) (entered g vs s) >>= fun u =>
            value keepAll ((inner g (rs.map ρ.ptr) s).view u) res >>= fun v => pure ((left s u).setO x v) : Comp St) := by
  rw [hexec]
  cases x <;> simp only [inner, entered, left, St.setO]

theorem adds_call (g : Head) {body : Stmt} (res : Expr) (x : Option Nat) (args : List Expr) (arrs : List Slice)
    (ih : ∀ (ρ : Places) (s : St), Adds (hexec (askO O) keepAll body ρ s) fun t r => ∀ k, Big O dur body ρ s k (upTo dur [] k t) (fin dur k t r))
    (ρ : Places) (s : St) : Adds (hexec (askO O) keepAll (.call g body res x args arrs) ρ s) fun t r =>
      ∀ k, Big O dur (.call g body res x args arrs) ρ s k (upTo dur [] k t) (fin dur k t r) := by
  rw [hexec_call]
  have h4 : ∀ (ρ' : Places) (u : St), Adds (value keepAll (ρ'.view u) res >>= fun v => pure ((left s u).setO x v) : Comp St) fun t r =>
      ∀ k, ∃ v, res.eval (ρ'.view u) = some v ∧ upTo dur [] k t = [.leak (res.leak (ρ'.view u))] ∧
        fin dur k t r = some ((left s u).setO x v, k) := fun ρ' u => by
    refine Adds.mono (Calm.adds (Calm.value (ρ'.view u) res) fun v => Adds.pure ((left s u).setO x v)) ?_
    rintro t r ⟨v, _, _, -, ⟨ev, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ k
    exact ⟨v, ev, rfl, rfl⟩
  have h3 : ∀ (ρ' : Places) (s' : St), Adds (hexec (askO O) keepAll body ρ' s' >>= fun u =>
      value keepAll (ρ'.view u) res >>= fun v => pure ((left s u).setO x v) : Comp St) fun t r => ∀ k, ∃ t3 r3, Big O dur body ρ' s' k t3 r3 ∧
        Then t3 r3 (fun u k' t' r' => ∃ v, res.eval (ρ'.view u) = some v ∧ t' = [.leak (res.leak (ρ'.view u))] ∧
          r' = some ((left s u).setO x v, k')) (upTo dur [] k t) (fin dur k t r) := fun ρ' s' => by
    refine Adds.mono (Adds.bind (ih ρ' s') (h4 ρ')) ?_
    rintro t r ⟨t3, r3, p, q⟩ k
    exact ⟨_, _, p k, then_cut k (by cases r3 <;> exact q)⟩
  refine Adds.mono (Calm.adds (Calm.values (ρ.view s) args) fun (vs : List Nat) => Calm.adds (Calm.regions (ρ.view s) arrs)
    fun (rs : List Region) => Calm.adds (Calm.check (g.fits vs.length (rs.map Region.len))) fun _ =>
      h3 (inner g (rs.map ρ.ptr) s) (entered g vs s)) ?_
  rintro t r ⟨vs, t1, _, c1, p1, ⟨rs, t2, _, c2, p2, ⟨_, _, t4, -, ⟨rfl, p3⟩, q, rfl⟩, rfl⟩, rfl⟩ k
  rw [(quiet_cut c1 _ k r).1, (quiet_cut c1 _ k r).2, (quiet_cut c2 _ k r).1, (quiet_cut c2 _ k r).2]
  obtain ⟨t3, r3, a, b⟩ := q k
  exact ⟨vs, rs, t1, t2, t3, r3, _, p1, p2, p3, a, b, rfl⟩

theorem adds_big (c : Stmt) : ∀ (ρ : Places) (s : St), Adds (hexec (askO O) keepAll c ρ s) fun t r =>
    ∀ k, Big O dur c ρ s k (upTo dur [] k t) (fin dur k t r) := by
  have calm : ∀ {t : Events} {a : St} {k : Nat} {B : Events → End → Prop}, commits t = 0 → B t (some (a, k)) →
      B (upTo dur [] k t) (fin dur k t (some a)) := fun {t a k _} c h => by
    rw [(quiet_end c k a).1, (quiet_end c k a).2]; exact h
  induction c with
  | skip =>
    refine fun ρ s => (Adds.pure s).mono ?_
    rintro t r ⟨rfl, rfl⟩ k
    exact ⟨rfl, rfl⟩
  | stop => exact fun ρ s tr => ⟨[], (List.append_nil _).symm, fun _ k => ⟨rfl, rfl⟩⟩
  | seq a b iha ihb =>
    refine fun ρ s => ((iha ρ s).bind (ihb ρ)).mono ?_
    rintro t r ⟨t1, r1, p, q⟩ k
    exact ⟨_, _, p k, then_cut k (by cases r1 <;> exact q)⟩
  | set x e =>
    refine fun ρ s => ((Calm.value (ρ.view s) e).adds fun v => Adds.pure (s.set x v)).mono ?_
    rintro t r ⟨v, _, _, -, ⟨p, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ k
    exact ⟨v, p, rfl, rfl⟩
  | put a i e =>
    refine fun ρ s => ((Calm.shown (ρ.view s) i).adds fun j => (Calm.value (ρ.view s) e).adds fun v =>
      (Calm.check (decide (j < (ρ.at a).len))).adds fun _ => Adds.pure (s.change (ρ.at a).a (wr · ((ρ.at a).off + j) v))).mono ?_
    rintro t r ⟨j, t1, _, c1, p1, ⟨v, _, _, -, ⟨p2, rfl⟩, ⟨_, _, _, -, ⟨rfl, p3⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ k
    exact calm (B := Big O dur (.put a i e) ρ s k) (by rw [commits_append, c1]; rfl) ⟨j, v, t1, p1, p2, of_decide_eq_true p3, rfl, rfl⟩
  | ite c a b iha ihb =>
    refine fun ρ s => ((Calm.shown (ρ.view s) c).adds (Q := fun v t r => ∀ k, if v = 0 then Big O dur b ρ s k (upTo dur [] k t) (fin dur k t r)
      else Big O dur a ρ s k (upTo dur [] k t) (fin dur k t r)) fun v => ?_).mono ?_
    · by_cases z : v = 0 <;> simp only [z, if_true, if_false]
      · exact ihb ρ s
      · exact iha ρ s
    · rintro t r ⟨v, t1, t2, c1, p, q, rfl⟩ k
      rw [(quiet_cut c1 t2 k r).1, (quiet_cut c1 t2 k r).2]
      exact ⟨v, t1, _, p, q k, rfl⟩
  | «for» i lo hi body ih =>
    have lp : ∀ ρ n j s, Adds (loop (fun k s => hexec (askO O) keepAll body ρ (s.set i k)) n j s) fun t r =>
        ∀ k, Iter (fun j s => Big O dur body ρ (s.set i j)) n j s k (upTo dur [] k t) (fin dur k t r) := fun ρ n => by
      induction n with
      | zero =>
        refine fun j s => (Adds.pure s).mono ?_
        rintro t r ⟨rfl, rfl⟩ k
        exact ⟨rfl, rfl⟩
      | succ n ihn =>
        refine fun j s => ((ih ρ (s.set i j)).bind (ihn (j + 1))).mono ?_
        rintro t r ⟨t1, r1, p, q⟩ k
        exact ⟨_, _, p k, then_cut k (by cases r1 <;> exact q)⟩
    refine fun ρ s => ((Calm.shown (ρ.view s) lo).adds fun l => (Calm.shown (ρ.view s) hi).adds fun h => lp ρ (h - l) l s).mono ?_
    rintro t r ⟨l, t1, _, c1, p1, ⟨h, t2, t3, c2, p2, q, rfl⟩, rfl⟩ k
    rw [(quiet_cut c1 _ k r).1, (quiet_cut c1 _ k r).2, (quiet_cut c2 _ k r).1, (quiet_cut c2 _ k r).2]
    exact ⟨l, h, t1, t2, _, p1, p2, q k, rfl⟩
  | call g body res x args arrs ih => exact adds_call g res x args arrs ih
  | xof d dst parts =>
    intro ρ s
    rw [hexec]
    refine Adds.mono (Calm.adds (Calm.regions (ρ.view s) parts) fun rs => Calm.adds (Calm.region (ρ.view s) dst) fun q =>
      Calm.adds (Calm.emit (by rfl)) fun _ => Calm.adds (Calm.xof _ _ _) fun y => Adds.pure _) ?_
    rintro t r ⟨rs, t1, _, c1, p1, ⟨q, t2, _, c2, p2, ⟨_, _, _, -, rfl, ⟨_, _, _, -, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ k
    exact calm (B := Big O dur (.xof d dst parts) ρ s k) (by rw [commits_append, commits_append, c1, c2]; rfl)
      ⟨rs, q, t1 ++ t2, (regs_snoc p2 _ p1).1, (regs_snoc p2 _ p1).2, (List.append_assoc ..).symm, rfl⟩
  | reveal x e =>
    refine fun ρ s => ((Calm.value (ρ.view s) e).adds fun v => Adds.last (.reveal [v]) (s.set x v)).mono ?_
    rintro t r ⟨v, _, _, -, ⟨p, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ k
    exact ⟨v, p, rfl, rfl⟩
  | reveals y z =>
    refine fun ρ s => ((Calm.region (ρ.view s) y).adds fun a => (Calm.region (ρ.view s) z).adds fun b =>
      (Calm.check (decide (a.len = b.len))).adds fun _ =>
        Adds.last (.reveal ((copy (ρ.ptr a) (ρ.ptr b) s).read (ρ.ptr a)).toList) (copy (ρ.ptr a) (ρ.ptr b) s)).mono ?_
    rintro t r ⟨a, t1, _, c1, p1, ⟨b, t2, _, c2, p2, ⟨_, _, _, -, ⟨rfl, p3⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ k
    exact calm (B := Big O dur (.reveals y z) ρ s k) (by rw [commits_append, commits_append, c1, c2]; rfl)
      ⟨a, b, t1, t2, p1, p2, of_decide_eq_true p3, rfl, rfl⟩
  | commit y z c =>
    refine fun ρ s => ((Calm.region (ρ.view s) y).adds fun a => (Calm.region (ρ.view s) z).adds fun b =>
      (Calm.check (decide (a.len = b.len))).adds fun _ =>
        Adds.last (.commit (((copy (ρ.ptr a) (ρ.ptr b) s).read (ρ.at a.a)).toList, ((copy (ρ.ptr a) (ρ.ptr b) s).read (ρ.at c)).toList))
          (copy (ρ.ptr a) (ρ.ptr b) s)).mono ?_
    rintro t r ⟨a, t1, _, c1, p1, ⟨b, t2, _, c2, p2, ⟨_, _, _, -, ⟨rfl, p3⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ k
    rw [(quiet_cut c1 _ k none).1, (quiet_cut c1 _ k _).2, (quiet_cut c2 _ k none).1, (quiet_cut c2 _ k _).2]
    refine ⟨a, b, t1, t2, p1, p2, of_decide_eq_true p3, ?_⟩
    by_cases h : dur k = true <;> simp [upTo, fin, passes, commits, h]
  | reply y z =>
    refine fun ρ s => ((Calm.region (ρ.view s) y).adds fun a => (Calm.region (ρ.view s) z).adds fun b =>
      Adds.last (.reply (s.read (ρ.ptr a)).toList (s.read (ρ.ptr b)).toList) s).mono ?_
    rintro t r ⟨a, t1, _, c1, p1, ⟨b, t2, _, c2, p2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ k
    exact calm (B := Big O dur (.reply y z) ρ s k) (by rw [commits_append, commits_append, c1, c2]; rfl) ⟨a, b, t1, t2, p1, p2, rfl, rfl⟩

theorem big_of_hexec (c : Stmt) : ∀ (ρ : Places) (s : St) (k : Nat) (r : Option St) (t : Events),
    (hexec (askO O) keepAll c ρ s).run.run [] = (r, t) → Ev.fault ∉ t →
    Big O dur c ρ s k (upTo dur [] k t) (if passes dur k t then r.map (·, k + commits t) else none) := by
  intro ρ s k r t e hn
  obtain ⟨t', e', p⟩ := adds_big (O := O) (dur := dur) c ρ s []
  rw [e] at e' p
  cases e'
  exact p hn k
theorem heap_trace {p : Proc} {sc : List Nat} (hc : p.body.wf p.head true [] [] = .ok sc) (O : Oracle) (ins : List Bytes) :
    heapTrace O p ins = trace O p ins := by
  let ρ : Places := ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length p.head.locals
  let m := p.head.frame [] (ins.map (·.toArray))
  have hat : ∀ a, ρ.at a = ⟨a, 0, (m.arr a).size⟩ ∨ ρ.at a = ⟨0, 0, 0⟩ ∧ m.arr a = #[] := fun a => by
    rw [frame_arr, List.getD_eq_getElem?_getD]
    rcases at_parts (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ins.length p.head.locals a with ⟨r, h1, h2⟩ | ⟨k, x, rfl, h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a < ins.length := by simpa using (List.getElem?_eq_some_iff.1 h1).1
      refine .inl (h2.trans ?_)
      simp [ha] at h1
      simp [← h1, List.getElem?_append_left, ha]
    · exact .inl (h2.trans (by simp [List.getElem?_append_right, h1]))
    · exact .inr ⟨h2, by rw [List.getElem?_eq_none (by simpa using h1)]; rfl⟩
  have hm : Apart (p.head.writable · = true) ρ m := by
    refine ⟨fun a => ?_, fun a c b i _ n x y => ?_⟩
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e]
      · exact Nat.le_of_eq (Nat.zero_add _)
      · exact Nat.zero_le _
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e] at x <;> rcases hat c with e' | ⟨e', -⟩ <;> rw [e'] at y <;>
        simp only [Region.has] at x y <;> omega
  have hv : ρ.view m = m := st_ext rfl (by simp [view_size, ρ, m, fresh, Head.frame]) fun a => by
    rw [view_arr]
    rcases hat a with e | ⟨e, e'⟩ <;> rw [e]
    · exact slice_all rfl
    · rw [e']; exact slice_zero
  have := (Twin.both (check keepAll (p.head.fits 0 (ins.map (·.length)))) fun _ => Stmt.twin (O := O) p.body hc hm) []
  rw [hv] at this
  exact this.1
theorem big_entry {p : Proc} {sc : List Nat} (hc : p.body.wf p.head true [] [] = .ok sc) (O : Oracle) (dur : Nat → Bool)
    (ins : List Bytes) (hn : Ev.fault ∉ trace O p ins) :
    p.head.fits 0 (ins.map (·.length)) = true ∧
    ∃ r, Big O dur p.body (inner p.head (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ⟨#[], (ins.map (·.toArray)).toArray⟩)
      (entered p.head [] ⟨#[], (ins.map (·.toArray)).toArray⟩) 0 (upTo dur [] 0 (trace O p ins)) r := by
  have f : p.head.fits 0 (ins.map (·.length)) = true := Decidable.byContradiction fun h =>
    hn (by rw [trace_of_not_fits O p ins (by simpa using h)]; simp)
  have e : trace O p ins = ((hexec (askO O) keepAll p.body (ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length p.head.locals)
      (p.head.frame [] (ins.map (·.toArray)))).run.run []).2 := by
    rw [← heap_trace hc]; unfold heapTrace Proc.hrun check; rw [f]; rfl
  have e1 : inner p.head (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ⟨#[], (ins.map (·.toArray)).toArray⟩ =
      ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length p.head.locals := by simp [inner]
  have e2 : entered p.head [] ⟨#[], (ins.map (·.toArray)).toArray⟩ = p.head.frame [] (ins.map (·.toArray)) := by simp [entered, Head.frame]
  rw [e1, e2]
  exact ⟨f, _, big_of_hexec p.body _ _ 0 _ _ (Prod.ext rfl e.symm) hn⟩

end Small
