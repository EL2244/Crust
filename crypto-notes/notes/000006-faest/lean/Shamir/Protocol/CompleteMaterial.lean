import Shamir.Protocol.CompleteDefs
import Shamir.Protocol.Layout
/-! The randomness of honest members is well formed. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
namespace Mat
variable {n ν : Nat} {ι : Type}

theorem times_add (b) (x y : K) : times b (x + y) = times b x + times b y := by cases b <;> simp [times]
theorem times_total (b) (l : List ι) (f : ι → K) : times b (total l f) = total l fun a => times b (f a) := map_total _ (times_add b) l f
theorem times_comm (b c) (x : K) : times b (times c x) = times c (times b x) := by cases b <;> cases c <;> rfl
theorem proj_times (A : Subfield) (b x) : A.proj (times b x) = times b (A.proj x) := by cases b <;> simp [times]

theorem sum_total (l : List ι) (f : ι → Fin n → K) : (sum fun i => total l (f · i)) = total l fun a => sum (f a) := total_comm ..

theorem eval_total (c : Table n ν) (l : List ι) (x : ι → Sharing n ν) :
    c.eval (fun i p => total l (x · i p)) = total l fun a => c.eval (x a) := by
  simp only [Table.eval, times_total, sum_total]
theorem eval_times (c : Table n ν) (b) (x : Sharing n ν) : c.eval (fun i p => times b (x i p)) = times b (c.eval x) := by
  simp only [Table.eval, sum, times_total, times_comm b]
theorem eval_add (c : Table n ν) (x y : Sharing n ν) : c.eval (fun i p => x i p + y i p) = c.eval x + c.eval y := by
  simp only [Table.eval, sum, times_add, total_add]
theorem proj_eval (A : Subfield) (c : Table n ν) (x : Sharing n ν) : A.proj (c.eval x) = c.eval fun i p => A.proj (x i p) := by
  simp only [Table.eval, sum, A.proj_total, proj_times]

theorem value_add (x y : Sharing n ν) : value (fun i p => x i p + y i p) = value x + value y := by simp only [value, sum, total_add]

variable {S : Scheme n}

theorem valid_iff {x : Sharing n S.ν} : S.valid x = true ↔ ∀ c ∈ S.checks, c.eval x = 0 := by simp [Scheme.valid]
theorem valid_total {l : List ι} {x : ι → Sharing n S.ν} (h : ∀ a ∈ l, S.valid (x a) = true) : S.valid (fun i p => total l (x · i p)) = true :=
  valid_iff.2 fun c m => by rw [eval_total]; exact total_eq_zero fun a ha => valid_iff.1 (h a ha) c m
theorem valid_add {x y : Sharing n S.ν} (h : S.valid x = true) (k : S.valid y = true) : S.valid (fun i p => x i p + y i p) = true :=
  valid_iff.2 fun c m => by rw [eval_add, valid_iff.1 h c m, valid_iff.1 k c m, K.add_zero]
theorem valid_times {x : Sharing n S.ν} (b) (h : S.valid x = true) : S.valid (fun i p => times b (x i p)) = true :=
  valid_iff.2 fun c m => by rw [eval_times, valid_iff.1 h c m]; cases b <;> rfl

theorem valid_mix {m k} (c : Table m k) {x : Fin m → Fin k → Sharing n S.ν} (h : ∀ j a, S.valid (x j a) = true) :
    S.valid (fun i p => c.eval fun j a => x j a i p) = true :=
  valid_total (x := fun j i p => total (finRange k) fun a => times (c j a) (x j a i p)) fun j _ =>
    valid_total (x := fun a i p => times (c j a) (x j a i p)) fun a _ => valid_times _ (h j a)

theorem sum_eval {m k} (c : Table m k) (x : Fin n → Sharing m k) : (sum fun i => c.eval (x i)) = c.eval fun j a => sum fun i => x i j a :=
  (eval_total c (finRange n) x).symm

theorem value_mix {m k} (c : Table m k) (x : Fin m → Fin k → Sharing n ν) :
    value (fun i p => c.eval fun j a => x j a i p) = c.eval fun j a => value (x j a) := by
  simp only [value, sum_eval]

theorem symm_total (l : List ι) (g : ι → ι → K) (s : ∀ a b, g a b = g b a) (z : ∀ a, g a a = 0) : total l (fun a => total l (g a)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total_cons, total_add, ih, z]
    rw [total_congr (l := l) (f := fun b => g b a) (g := g a) fun b _ => s b a]
    simp

theorem total_pick [DecidableEq ι] {l : List ι} (nd : l.Nodup) {j} (m : j ∈ l) (v : K) (f : ι → K) :
    total l (fun i => if j = i then v else f i) = v + total l fun i => if i = j then 0 else f i := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    have nd := List.nodup_cons.1 nd
    simp only [total_cons]
    by_cases e : j = a
    · subst e
      rw [total_congr (l := l) (g := fun i => if i = j then 0 else f i) fun i hi => by
        have : i ≠ j := fun e => nd.1 (e ▸ hi)
        simp [this, this.symm]]
      simp
    · rw [ih nd.2 (by simpa [e] using m), ite_eq_right e, ite_eq_right (Ne.symm e)]; grind

theorem proj_read {G : Committee n} (s : Source G) (id A t k p) : A.proj (s.read id A t k p) = s.read id A t k p := proj_gather ..

variable {G : Committee n} {F : Full G} {C P D}

theorem streams (g : F.Good C P D) (h : F.AllHonest) (i j s) : F.streams i s = F.streams j s :=
  g.same s (by simp [hidden, h _]) i j

theorem read_eq (g : F.Good C P D) (h : F.AllHonest) (r i j id A t k p) : (F.source r i).read id A t k p = (F.source r j).read id A t k p := by
  simp only [Source.read, Full.source, streams g h i j]

theorem deal_valid (g : F.Good C P D) (s : Source G) (A v t k) : G.scheme.valid (s.deal A v t k) = true ∧ value (s.deal A v t k) = v := by
  have L := g.laws.forCourt s.i
  unfold Source.deal
  exact ⟨valid_add (L.one v).1 (L.fill _).1, by rw [value_add, (L.one v).2, (L.fill _).2.1, K.add_zero]⟩

theorem dealt_eq (g : F.Good C P D) (h : F.AllHonest) {r i j A v t k m} (hv : A.proj v = v)
    (hm : G.scheme.court j i = true → ∀ p, m p = (F.source r j).deal A v t k i p) :
    (F.source r i).dealt A j t k m = (F.source r j).deal A v t k i := by
  have L := g.laws.forCourt j
  funext p
  unfold Source.dealt
  by_cases c : G.scheme.court j i = true
  · rw [ite_eq_left (by exact c), hm c]
    simp only [Source.deal, Table.scale, Scheme.filled, A.proj_add, proj_times, proj_eval, hv, proj_read]
  · rw [ite_eq_right (by exact c)]
    have c : G.scheme.court j i = false := by simpa using c
    have a : (F.source r j).i = j := rfl
    have b : (F.source r i).i = i := rfl
    simp only [Source.deal, a, b, Table.scale, L.oneOutside i p c, (L.fill _).2.2 i c, read_eq g h r i j, times]
    simp

theorem inbox_eq (h : F.AllHonest) {r i j key} (f : F.forces r i = false) (m : key ∈ G.keys (F.op r) j i) :
    F.inbox r i j key = (F.me r j).content (F.op r) i key := by
  rw [Full.inbox_honest (h j) f, ite_eq_left m]

theorem content_deal (me : Me G) (op i b k p) : me.content op i (.deal b k p) = me.dealing i (.deal b k p) := by cases op <;> rfl
theorem content_input (me : Me G) (op i a b p) : me.content op i (.input a b p) = me.dealing i (.input a b p) := by cases op <;> rfl

theorem zeroShare (g : F.Good C P D) (h : F.AllHonest) (r A t l) : (sum fun i => (F.source r i).zeroShare A t l) = 0 := by
  refine symm_total _ (fun i j => if j = i then 0 else (F.source r i).read (if i < j then .pad i j else .pad j i) A t l 0) (fun i j => ?_) fun i => ite_eq_left rfl
  by_cases e : j = i
  · simp [e]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), read_eq g h r i j]
    by_cases a : i < j
    · rw [ite_eq_left a, ite_eq_right (by omega)]
    · rw [ite_eq_right a, ite_eq_left (by omega)]

theorem deal_mem {op : Op n} {b i j k p} (x : b < op.batches) (s : G.seeded = false) (c : G.scheme.court j i = true) :
    Key.deal b k p ∈ G.keys op j i := by
  have : Key.deal b k p ∈ G.dealKeys op j i := by
    simp only [Committee.dealKeys, s, c]
    simp only [Bool.false_eq_true, Bool.true_eq_false, or_self, ite_false, List.mem_flatMap, List.mem_map]
    exact ⟨_, List.mem_range.2 x, k, List.mem_finRange _, p, List.mem_finRange _, rfl⟩
  cases op with
  | draw => exact this
  | layer => exact List.mem_append_left _ this
  | _ => simp [Op.batches] at x

theorem pool_succ (r i) : (F.state (r + 1) i).pool = (F.source r i).receive (F.op r).batches (F.state r i).pool (F.inbox r i) := by
  rw [Full.state_succ']; generalize F.inbox r i = inbox; cases F.op r <;> rfl

theorem pool (g : F.Good C P D) (h : F.AllHonest) (s : G.seeded = false) (r u b j k) :
    G.scheme.valid (fun i => (F.state r i).pool.share u b j k) = true ∧
      value (fun i => (F.state r i).pool.share u b j k) = sum fun i => (F.state r i).pool.plus u b j k := by
  induction r with
  | zero => exact ⟨Scheme.valid_zero, by show value (fun _ _ => 0) = sum fun _ => 0; simp [value]⟩
  | succ r ih =>
    have st (i) : (F.source r i).step = r := rfl
    simp only [pool_succ, Source.receive, Source.pads, st]
    by_cases x : u = r ∧ b < (F.op r).batches
    · simp only [x, and_self, ite_true]
      have f (i) : F.forces r i = false := by
        unfold Full.forces
        split <;> first | rfl | (rename_i y; simp [y, Op.batches] at x)
      have d : (fun i => (F.source r i).dealt .big j b k fun p => F.inbox r i j (.deal b k p)) =
          (F.source r j).deal .big ((F.source r j).secret b k) b k := by
        funext i
        refine dealt_eq g h (by simp) fun c p => ?_
        rw [inbox_eq h (f i) (deal_mem x.2 s c), content_deal]; rfl
      rw [d]
      refine ⟨(deal_valid g ..).1, (deal_valid g ..).2.trans ?_⟩
      have e1 (i : Fin n) : (if j = (F.source r i).i then (F.source r i).secret b k +
            sum fun l => if l = j then 0 else (F.source r i).read (.pad j l) .big b k 0
          else (F.source r i).read (.pad j (F.source r i).i) .big b k 0) =
          if j = i then (F.source r j).secret b k + sum fun l => if l = j then 0 else (F.source r j).read (.pad j l) .big b k 0
          else (F.source r j).read (.pad j i) .big b k 0 := by
        by_cases y : j = i
        · subst y; rfl
        · rw [ite_eq_right y, ite_eq_right (by exact y), read_eq g h r i j]; rfl
      simp only [e1]
      refine Eq.symm ((total_pick (List.nodup_finRange n) (List.mem_finRange j) _ _).trans ?_)
      exact (by grind : ∀ a b : K, a + b + b = a) _ _
    · simp only [x, ite_false]; exact ih

end Mat
open Mat

theorem materialStep : MaterialStep := fun n G F C P D g h => by
  refine ⟨fun r t e x => ?_, fun r A t => zeroShare g h .., fun bits u a b e m => ?_⟩
  · cases s : G.seeded
    · let o := (F.op r).supply.origin t
      have d : (fun i => (F.me r i).shamirShare (F.op r) (F.inbox r i) e.2 t) = fun i p => pick e.2 o r
          fun u b a => (G.scheme.mix a).eval fun j k => (F.state (r + 1) i).pool.share u b j k p := by
        funext i p
        simp only [Me.shamirShare, Source.double, s, Bool.false_eq_true, ite_false, pool_succ]; rfl
      have d' : (fun i => (F.me r i).additiveShare (F.op r) e.2 t) = fun i => pick e.2 o r
          fun u b a => (G.scheme.mix a).eval ((F.state (r + 1) i).pool.plus u b) := by
        funext i
        simp only [Me.additiveShare, Source.additive, s, Bool.false_eq_true, ite_false, pool_succ]; rfl
      dsimp only
      rw [d, d']
      refine ⟨pick_valid _ _ _ fun u b a => valid_mix _ fun j k => (pool g h s ..).1, ?_⟩
      simp only [value, sum, pick_total]
      congr 1; funext u b a
      refine (value_mix ..).trans (Eq.trans ?_ (sum_eval ..).symm)
      congr 1; funext j k
      exact (pool g h s ..).2
    · have d : (fun i => (F.source r i).seededShare e.2 t) = fun i p => total G.quorums fun Q =>
          (G.scheme.one (setOf Q)).scale ((F.source r ⟨0, by have := g.laws.minority; omega⟩).read (.group Q) e.2 t 0 0) i p := by
        funext i p
        exact total_congr fun Q _ => by rw [read_eq g h r i]; rfl
      simp only [Me.shamirShare, Me.additiveShare, Source.double, Source.additive, s, ite_true]
      show G.scheme.valid (fun i => (F.source r i).seededShare e.2 t) = true ∧ value (fun i => (F.source r i).seededShare e.2 t) =
        sum fun i => sum ((F.source r i).seededShare e.2 t) + (F.source r i).zeroShare e.2 t G.ν
      refine ⟨by rw [d]; exact valid_total fun Q m => ((g.laws.sets _ (of_decide_eq_true (List.mem_filter.1 m).2)).one _).1, ?_⟩
      rw [sum, total_add]
      have := zeroShare g h r e.2 t G.ν
      rw [sum] at this
      rw [this, K.add_zero]; rfl
  · have d : (fun i => (F.source 0 i).inputShare (F.inbox 0 i) a b) =
        (F.source 0 (G.roles.owner a b)).deal .F2 (.ofBool ((F.input (G.roles.owner a b) a).getD b false)) b a := by
      funext i
      refine dealt_eq g h (by simp) fun c p => ?_
      rw [inbox_eq h (by simp [Full.forces, e]), content_input]
      · rfl
      · rw [e]
        simp only [Committee.keys, List.mem_flatMap, List.mem_filter, List.mem_map]
        exact ⟨(a, b), ⟨m, by simp [c]⟩, p, List.mem_finRange _, rfl⟩
    rw [d]; exact (deal_valid g ..).1

end Faest.Shamir
