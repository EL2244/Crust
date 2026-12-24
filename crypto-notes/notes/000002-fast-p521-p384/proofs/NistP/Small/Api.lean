import NistP.Small.ApiReal
import NistP.Small.Check.Glue
/-! # What the functions of fastp.h promise (statements), for functions on words, one for each path, that the checks accept -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open Isa (W Calls Fn)
open NistP.SmallBase.Trace (real RTree)
variable (C : Curve) (K : Consts) (ι : ℕ → List ℕ)

/-- The inputs: strings of the right lengths, with n bytes of the digest h.  In ECDH the first 32 bytes of r are the seed, which are arbitrary; a peer's tables are at the random scale that its seed gives. -/
structure Strings (n : ℕ) (d k h x y r s : Bytes) (ok : ℕ) (a : ℕ) : Prop where
  scalar : a ∈ [0, 1, 2, 5] → ι 0 = values d ∧ d.length = C.bytes
  nonce : a = 2 → ι 1 = values k ∧ k.length = C.bytes
  digest : a ∈ [2, 3, 4] → ι 2 = values h ∧ h.length = n
  point : a ∈ [1, 3, 4] → (ι 3 = values x ∧ x.length = C.bytes) ∧ ι 4 = values y ∧ y.length = C.bytes
  signature : a ∈ [3, 4] → (ι 5 = values r ∧ r.length = C.bytes) ∧ ι 6 = values s ∧ s.length = C.bytes
  bound : a ∈ [4, 5] → ι 7 = [ok]
  secret : a ∈ [0, 2] → HasComb K 1 ι C.G
  public' : a ∈ [3, 4] → HasPublic C K ι 300 C.G
  key : a = 4 → ok ≠ 0 → ∃ P, Names C x y P ∧ HasPublic C K ι 400 P
  peer : a = 5 → ok ≠ 0 → ∃ P, Names C x y P ∧ HasComb K 3 (laid [(12, [factorFor true r])] ι) P
  seed : a ∈ [1, 5] → ι 5 = values r ∧ r.length = C.bytes

/-- The status and the bytes of the output. -/
def Answer (d k h x y r s : Bytes) (ok : ℕ) : ℕ → List (List ℕ) → Prop
  | 0, out => if InRange C d then ∃ u v : C.F, IsAff ((beNat d : C.S) • C.G) u v ∧ out = [0] :: shown (beBytes C.bytes u.val ++ beBytes C.bytes v.val) else out = refusal (2 * C.bytes)
  | 2, out => let e := Exec.bits2int C.toParams h
    if InRange C d ∧ InRange C k ∧ ∃ a b, C.EcdsaSigns (beNat d) (beNat k) e a b then
      ∃ a b, a < C.n ∧ b < C.n ∧ C.EcdsaSigns (beNat d) (beNat k) e a b ∧ out = [0] :: shown (beBytes C.bytes a ++ beBytes C.bytes b)
    else out = refusal (2 * C.bytes)
  | 3, out => out = [[if ∃ P, Names C x y P ∧ Valid C P h r s then 0 else 1]]
  | 4, out => out = [[if ok ≠ 0 ∧ ∃ P, Names C x y P ∧ Valid C P h r s then 0 else 1]]
  | a, out => if InRange C d ∧ (a = 5 → ok ≠ 0) ∧ ∃ P, Names C x y P then ∃ P u, Names C x y P ∧ C.EcdhSecret (beNat d) P u ∧ out = [0] :: shown (beBytes C.bytes u.val)
    else out = refusal C.bytes

variable {C K ι} {R : C.S} {n a ok : ℕ} {d k h x y r s : Bytes}

theorem zeros_hold : RTree.Holds (ideal C R) (.ret [] ((real C.p (ideal C R) ι).num 1 :: .replicate n ((real C.p (ideal C R) ι).num 0))) (refusal n) := ⟨by simp, rfl⟩

/-- The secrets are in range, or the run on them is not reached. -/
theorem api_real (o : K.Of C R) (w : Writable (K.shape 2) true) (ha : a < 6) (I : Strings C K ι n d k h x y r s ok a) :
    (∃ out, (api (real C.p (ideal C R) ι) K a n).Holds (ideal C R) out ∧ Answer C d k h x y r s ok a out) ∨
    (api (real C.p (ideal C R) ι) K a n true).Holds (ideal C R) [] ∧ Answer C d k h x y r s ok a (refusal (outBytes C.bytes a)) ∧
      ((a < 3 ∨ a = 5) ∧ ¬ InRange C d ∨ a = 2 ∧ ¬ InRange C k) := by
  have nil : RTree.Holds (ideal C R) (.ret [] []) [] := ⟨by simp, rfl⟩
  interval_cases a
  · obtain ⟨e, l⟩ := I.scalar (by simp)
    by_cases v : InRange C d
    · obtain ⟨u, z, a, b⟩ := key_real o e l v (I.secret (by simp))
      exact .inl ⟨_, b, by rw [Answer, if_pos v]; exact ⟨u, z, a, rfl⟩⟩
    · exact .inr ⟨nil, by simp [Answer, v, outBytes], .inl ⟨by simp, v⟩⟩
  · obtain ⟨e, l⟩ := I.scalar (by simp)
    obtain ⟨⟨ex, lx⟩, ey, ly⟩ := I.point (by simp)
    by_cases c : K.times
    · simp only [api, c, if_true, Bool.false_eq_true, if_false]
      by_cases v : InRange C d ∨ ¬ ∃ P, Names C x y P
      · refine .inl (located_real o ex ey lx ly (Q := Answer C d k h x y r s ok 1) (fun c => ⟨_, zeros_hold, by simp [Answer, c, o.size]⟩) fun P hP => ?_)
        have v := v.resolve_right (not_not.2 ⟨P, hP⟩)
        obtain ⟨sr, f0, f1⟩ := seeded_real (R := R) o (on := true) fun _ => (I.seed (by simp)).imp_right (· ▸ o.small.2.2)
        rw [sr]
        obtain ⟨u, a, b⟩ := Whole.shared_real (ι := laid [(12, [factorFor true r]), (16, [beNat x]), (17, [beNat y])] ι) (o.whole.2.1 c) rfl o K.hom e l rfl rfl rfl hP.1 hP.2.1 f0 f1 hP.2.2 v
        exact ⟨_, b, by simp only [Answer]; rw [if_pos ⟨v, by simp, P, hP⟩]; exact ⟨P, u, hP, a, rfl⟩⟩
      · rw [not_or, not_not] at v
        obtain ⟨_, a, rfl⟩ := located_real o ex ey lx ly (Q := (· = [])) (bad := .ret [] (_ :: .replicate K.size _)) (go := fun _ => .ret [] []) (fun c => absurd v.2 c) fun _ _ => ⟨_, nil, rfl⟩
        exact .inr ⟨a, by simp [Answer, v.1, outBytes], .inl ⟨by simp, v.1⟩⟩
    simp only [api, c, if_true, Bool.false_eq_true, if_false]
    by_cases z : K.method = 0; swap
    · simp only [z, if_false]
      have sd := (I.seed (by simp)).imp_right fun e : r.length = _ => show 32 ≤ r.length from e ▸ o.small.2.2
      by_cases v : InRange C d ∨ ¬ ∃ P, Names C x y P
      · refine .inl (windowPoint_real o z sd ex ey lx ly (Q := Answer C d k h x y r s ok 1) (bad := .ret [] (_ :: .replicate K.size _))
          (go := fun t => byMethod (with' (real C.p (ideal C R) ι) t) K) (fun c => ⟨_, zeros_hold, by simp [Answer, c, o.size]⟩) fun P t hP hc lt => ?_)
        have v := v.resolve_right (not_not.2 ⟨P, hP⟩)
        obtain ⟨u, w, a, b⟩ := byMethod_real (ι := laid t ι) o z hP.2.2.ne_zero hc
          (by rw [laid, List.lookup_eq_none_iff.2 fun a ha => by have := lt a ha; simp; omega]; exact e) l v.1 v.2
        exact ⟨_, b, by simp only [Answer]; rw [if_pos ⟨v, by simp, P, hP⟩]; exact ⟨P, u, hP, ⟨w, a⟩, rfl⟩⟩
      · rw [not_or, not_not] at v
        obtain ⟨_, a, rfl⟩ := windowPoint_real o z sd ex ey lx ly (Q := (· = [])) (bad := .ret [] (_ :: .replicate K.size _)) (go := fun _ => .ret [] [])
          (fun c => absurd v.2 c) fun _ _ _ _ _ => ⟨_, nil, rfl⟩
        exact .inr ⟨a, by simp [Answer, v.1, outBytes], .inl ⟨by simp, v.1⟩⟩
    simp only [z, if_true]
    by_cases v : InRange C d ∨ ¬ ∃ P, Names C x y P
    · refine .inl (point_real o (fun _ => (I.seed (by simp)).imp_right (· ▸ o.small.2.2)) w ex ey lx ly (Q := Answer C d k h x y r s ok 1) (bad := .ret [] (_ :: .replicate K.size _))
        (go := fun t => times (with' (real C.p (ideal C R) ι) t) K 2 false) (fun c => ⟨_, zeros_hold, by simp [Answer, c, o.size]⟩) fun P t hP hc lt => ?_)
      have v := v.resolve_right (not_not.2 ⟨P, hP⟩)
      obtain ⟨u, z, a, b⟩ := times_real (ι := laid t ι) o (i := 2) (by simp) false hP.2.2.ne_zero (hc [] _ (by simp))
        (by rw [laid, List.lookup_eq_none_iff.2 fun a ha => by have := lt a ha; simp; omega]; exact e) l v.1 v.2
      exact ⟨_, b, by simp only [Answer]; rw [if_pos ⟨v, by simp, P, hP⟩]; exact ⟨P, u, hP, ⟨z, a⟩, by simp⟩⟩
    · rw [not_or, not_not] at v
      obtain ⟨_, a, rfl⟩ := point_real o (fun _ => (I.seed (by simp)).imp_right (· ▸ o.small.2.2)) w ex ey lx ly (Q := (· = [])) (bad := .ret [] (_ :: .replicate K.size _)) (go := fun _ => .ret [] [])
        (fun c => absurd v.2 c) fun _ _ _ _ _ => ⟨_, nil, rfl⟩
      exact .inr ⟨a, by simp [Answer, v.1, outBytes], .inl ⟨by simp, v.1⟩⟩
  · obtain ⟨e0, l0⟩ := I.scalar (by simp)
    obtain ⟨e1, l1⟩ := I.nonce rfl
    obtain ⟨e2, l2⟩ := I.digest (by simp)
    by_cases v : InRange C d; swap
    · exact .inr ⟨nil, by simp [Answer, v, outBytes], .inl ⟨by simp, v⟩⟩
    by_cases u : InRange C k; swap
    · exact .inr ⟨nil, by simp [Answer, u, outBytes], .inr ⟨rfl, u⟩⟩
    obtain ⟨F, t, f1, f2, f3, f4⟩ := I.secret (by simp)
    obtain ⟨out, a, b⟩ := signing_real (ι := laid [(12, [Exec.bits2int C.toParams h])] ι) o e0 l0 v ⟨F, t, f1, f2, fun m hm => by
      simpa only [laid, List.lookup, show (100 + 2 * m == 12) = false by simp; omega, show (101 + 2 * m == 12) = false by simp; omega, Option.getD_none] using f3 m hm, f4⟩
      e1 rfl l1 (bits2int_lt C h) u
    refine .inl ⟨out, ?_, ?_⟩
    · obtain ⟨_, _, z⟩ := program_ret (K := K) (real C.p (ideal C R) (laid [(12, [Exec.bits2int C.toParams h])] ι)) (show 2 < 3 by decide)
      simp only [api, digest_real o e2 l2, Bool.false_eq_true, if_false, with_real, show (real C.p (ideal C R) ι).inp = ι from rfl]
      rw [z] at a ⊢
      exact ⟨List.forall_mem_append.2 ⟨fine_real, a.1⟩, a.2⟩
    · simp only [Answer]
      rcases b with ⟨r, σ, b⟩ | b
      · rw [if_pos ⟨v, u, _, _, b.2.2.1⟩]; exact ⟨r, σ, b⟩
      · rw [if_neg fun c => b.2 c.2.2, b.1, shown_zeros]
  · obtain ⟨e2, l2⟩ := I.digest (by simp)
    obtain ⟨⟨ex, lx⟩, ey, ly⟩ := I.point (by simp)
    obtain ⟨⟨er, lr⟩, es, ls⟩ := I.signature (by simp)
    exact .inl ⟨_, verify_real o w (I.public' (by simp)) e2 l2 ex ey er es lx ly lr ls, rfl⟩
  · obtain ⟨e2, l2⟩ := I.digest (by simp)
    obtain ⟨⟨ex, lx⟩, ey, ly⟩ := I.point (by simp)
    obtain ⟨⟨er, lr⟩, es, ls⟩ := I.signature (by simp)
    exact .inl ⟨_, verifyPrepared_real o w (I.public' (by simp)) e2 l2 ex ey er es (I.bound (by simp)) lx ly lr ls (I.key rfl), rfl⟩
  · obtain ⟨e, l⟩ := I.scalar (by simp)
    have e7 : (real C.p (ideal C R) ι).call "items" 0 [(real C.p (ideal C R) ι).inp 7] = [ok] := show ((ι 7).map ([·])).getD 0 [] = _ by rw [I.bound (by simp)]; rfl
    by_cases z : ok ≠ 0; swap
    · exact .inl ⟨_, ⟨by simp, ok, e7, by rw [if_neg z]; exact zeros_hold⟩, by simp [Answer, z, o.size]⟩
    obtain ⟨P, hP, hc⟩ := I.peer rfl z
    by_cases v : InRange C d
    · obtain ⟨u, t, a, b⟩ := times_real o (i := 3) (by simp) false hP.2.2.ne_zero hc e l v.1 v.2
      exact .inl ⟨_, ⟨by simp, ok, e7, by rw [if_pos z, (seeded_real o fun _ => (I.seed (by simp)).imp_right (· ▸ o.small.2.2)).1]; exact b⟩, by simp only [Answer]; rw [if_pos ⟨v, fun _ => z, P, hP⟩]; exact ⟨P, u, hP, ⟨t, a⟩, by simp⟩⟩
    · exact .inr ⟨⟨by simp, ok, e7, by rw [if_pos z]; exact nil⟩, by simp [Answer, v, outBytes], .inl ⟨by simp, v⟩⟩

theorem Strings.congr {ι' : ℕ → List ℕ} (o : K.Of C R) (e : ∀ i < rawBase, ι' i = ι i) (I : Strings C K ι n d k h x y r s ok a) : Strings C K ι' n d k h x y r s ok a := by
  have pub {b P} (hb : b ≤ 400) : HasPublic C K ι b P → HasPublic C K ι' b P := fun ⟨t, a, c⟩ => ⟨t, a, fun m hm => by
    have := o.few 0 (by decide)
    simp only
    rw [e, e]; exact c m hm
    all_goals unfold rawBase; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c => (I.secret c).congr e (o.few 1 (by decide)), fun c => pub (by decide) (I.public' c),
    fun c z => (I.key c z).imp fun _ q => ⟨q.1, pub le_rfl q.2⟩, fun c z => (I.peer c z).imp fun _ q => ⟨q.1, q.2.congr (fun i hi => by simp only [laid, e i hi]) (o.few 3 (by decide))⟩, ?_⟩ <;>
    simp only [e _ (show 0 < rawBase by decide), e _ (show 1 < rawBase by decide), e _ (show 2 < rawBase by decide), e _ (show 3 < rawBase by decide),
      e _ (show 4 < rawBase by decide), e _ (show 5 < rawBase by decide), e _ (show 6 < rawBase by decide), e _ (show 7 < rawBase by decide)]
  exacts [I.scalar, I.nonce, I.digest, I.point, I.signature, I.bound, I.seed]

omit rt in
theorem early_along {α δ} (S : Trace.Sig α δ) (a n) : paths (api S K a n true) = paths (api S K a n) ∧ ∀ π, along false (api S K a n true) π = along false (api S K a n) π := by
  unfold api
  split
  · obtain ⟨_, _, e⟩ := program_ret (K := K) S (show 0 < 3 by decide)
    rw [e]; exact ⟨rfl, fun π => by cases π <;> rfl⟩
  · simp only [if_true, Bool.false_eq_true, if_false]
    split_ifs <;> refine ⟨rfl, fun π => ?_⟩ <;> rcases π with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩⟩ <;> rfl
  · obtain ⟨_, _, e⟩ := program_ret (K := K) (with' S [(12, digest S K n)]) (show 2 < 3 by decide)
    rw [e]; exact ⟨rfl, fun π => by cases π <;> rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun π => by rcases π with _ | ⟨_ | _, _ | _⟩ <;> rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩

omit rt in
theorem opens_of {I : Trace.Ideal} {p ι'} {π} (ha : a < 6) (s : a ≠ 3 ∧ a ≠ 4) (m : π ∈ paths (api (real p I ι') K a n true)) (t : (along true (api (real p I ι') K a n true) π).Holds I []) : opens K a π := by
  unfold opens
  interval_cases a <;> simp only [api] at m t
  · simp_all [paths]
  · cases c : K.times <;> by_cases z : K.method = 0 <;> simp only [c, z, windowPoint, point, pointAt, located, paths, Bool.false_eq_true, if_true, if_false, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m t ⊢ <;>
      rcases m with rfl | rfl | rfl | rfl <;> first | rfl | cases t.2
  · simp_all [paths]
  · omega
  · omega
  · simp only [paths, if_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> first | rfl | cases t.2

omit rt in
theorem first_eval {F : Calls} {f : Fn} {t} (h : (firstOf f t).outs.all (·.lt ((firstOf f t).nIn + ((firstOf f t).body.map (·.width)).sum))) (x) :
    (firstOf f t).eval F x = (f.eval F x).take t := by
  simp only [firstOf, Fn.eval, ← List.map_take] at h ⊢
  generalize (List.foldl _ (f.nIn, 0) f.body).2 = m at h ⊢
  refine List.map_congr_left fun a ha => Isa.Atom.eval_congr (fun i hi => ?_) (List.all_eq_true.1 h a ha)
  have size : ∀ (l : List Isa.Stmt) (v : Array W), (l.foldl (Isa.Stmt.exec F.fn) v).size = v.size + (l.map (·.width)).sum := fun l => by
    induction l with
    | nil => simp
    | cons s l ih => intro v; rw [List.foldl_cons, ih, Isa.Stmt.exec_size]; simp [add_assoc]
  simp only [Fn.nodes]
  conv_rhs => rw [← List.take_append_drop m f.body, List.foldl_append]
  exact (Isa.foldl_exec_old _ (f.body.drop m) _ _ (by rw [size]; simpa using hi)).symm

theorem either_sound {X : Format C.p} {F : Calls} {means given f want} {E : Trace.Expected} (N : E.Natural) (c : eitherCheck X.le means given f want E = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X (ideal C R) (F.fn g) k (means g)) {w} (G : ∀ g ∈ given, g.Holds X ι w)
    {out} (h : ∀ ι', (∀ i < rawBase, ι' i = ι i) → (E (real C.p (ideal C R) ι')).Holds (ideal C R) out) : Shows X (f.eval F w) want out :=
  (Bool.or_eq_true _ _ ▸ c).elim (fun c => netCheck_sound basic N free_asks c M G h)
    fun c => netCheck_sound basic N free_asks c (fun g a k m x L hL => M g a k m x L (List.mem_filter.1 hL).1) G h

/-- STATUS: if the check `apiOk` passes for one of the six functions of fastp.h and its calls mean what is said of them, then on words that hold the inputs one path is taken and its results meet `Answer`. -/
theorem api_sound {D : Dump} {R : ℕ} (good : D.Ok C R) {X : Format C.p} {F : List Bool → Calls} {given fn apart} (ha : a < 6) (c : D.apiOk a n given X.le fn apart = true)
    (M : ∀ π g args k, .app g args k ∈ (fn π).1.body → Means X (ideal C R) ((F π).fn g) k ((fn π).2 g)) {w : List W} (G : ∀ g ∈ given, g.Holds X ι w)
    (I : Strings C D.consts ι n d k h x y r s ok a) :
    ∃ π ∈ paths (api unit D.consts a n), ∃ ks out, Outcomes ks π ∧ Shows X (((fn π).1.eval (F π) w).take π.length) (testsWant π.length) ks ∧
      Shows X (((fn π).1.eval (F π) w).drop π.length) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out := by
  have o := good.of apart
  let ι0 (i : ℕ) := if i < rawBase then ι i else [0]
  have cp (ι' : ℕ → List ℕ) (e : ∀ i < rawBase, ι' i = ι i) : cap (real C.p (ideal C R) ι') = real C.p (ideal C R) ι0 := by
    simp only [cap, real, ι0]; congr 1; funext i; split <;> simp [*]
  have ps (b) : paths (api (real C.p (ideal C R) ι0) (D.consts apart) a n b) = paths (api unit (D.consts apart) a n b) := by
    rw [← api_map _ (S := real C.p (ideal C R) ι0) (T := unit) (φ := fun _ => ()) (g := fun _ => ()) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl), paths_map]
  have same : paths (api unit (D.consts apart) a n) = paths (api unit D.consts a n) := by
    interval_cases a <;> simp only [api, program, verify, verifyPrepared, scalars', show (D.consts apart).base = D.has 2 from rfl, show (D.consts apart).times = D.has 3 from rfl,
      show D.consts.base = D.has 2 from rfl, show D.consts.times = D.has 3 from rfl, show (D.consts apart).method = D.method from rfl, show D.consts.method = D.method from rfl,
      show (D.consts apart).opens = D.has 6 from rfl, show D.consts.opens = D.has 6 from rfl] <;>
      cases D.has 2 <;> cases D.has 3 <;> cases D.method <;> cases D.has 6 <;> rfl
  have sz : (D.consts apart).size = C.bytes := o.size
  simp only [Dump.apiOk, List.all_eq_true, Bool.and_eq_true, sz] at c
  have rest (π) : (restOf (fn π).1 π.length).eval (F π) w = ((fn π).1.eval (F π) w).drop π.length := by simp [restOf, Fn.eval, Fn.nodes, List.map_drop]
  have tests (π) (m : π ∈ paths (api unit (D.consts apart) a n)) {ks} (t : (along false (api (real C.p (ideal C R) ι0) (D.consts apart) a n true) π).Holds (ideal C R) ks) :
      Shows X (((fn π).1.eval (F π) w).take π.length) (testsWant π.length) ks :=
    first_eval (List.all_eq_true.2 (c π m).1.1.1) w ▸ either_sound (expected_natural _ false a n π) (c π m).1.1.2
      (fun g a k e => M π g a k (List.mem_of_mem_take e)) G fun ι' e => by
        simp only [expected, cp ι' e]; exact lower_real _ basic.toBasic _ _ _ _ _ _ _ t
  have I0 : Strings C (D.consts apart) ι0 n d k h x y r s ok a := Strings.congr o (fun i hi => if_pos hi) ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.9, I.10, I.11⟩
  rcases api_real o (good.writable 2 (by decide)) ha I0 with ⟨out, t, q⟩ | ⟨t, q, bad⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    rw [ps] at m
    refine ⟨π, same ▸ m, ks, out, oc, tests π m ((early_along _ a n).2 π ▸ t1), rest π ▸ either_sound (expected_natural _ true a n π) (c π m).1.2 (M π) G
      fun ι' e => by simp only [expected, cp ι' e]; exact lower_real _ basic.toBasic _ _ _ _ _ _ _ t2, q⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    have all := opens_of ha (by omega) m t2
    rw [ps, (early_along _ a n).1] at m
    refine ⟨π, same ▸ m, ks, _, oc, tests π m t1, rest π ▸ ?_, q⟩
    have rf := (c π m).2
    simp only [all, Bool.not_true, Bool.false_or, List.all_eq_true] at rf
    have go (j) (hj : j ∈ (if a < 2 ∨ a = 5 then [0] else if a = 2 then [0, 1] else [])) {b : Bytes} (e : ι j = values b) (l : b.length = C.bytes) (v : ¬ InRange C b) :=
      refuseCheck_sound (R := R) (F := F π) (x := w) (rf j hj) (M π) G (by split_ifs at hj <;> simp at hj <;> unfold rawBase <;> omega) (by rw [e, values, List.length_map, l])
        (by rw [e, bigEndian_values, o.n]; exact v)
    simp only [resultWant, List.length_cons, List.length_map, List.length_range, Nat.add_sub_cancel] at go
    rcases bad with ⟨z, v⟩ | ⟨rfl, v⟩
    · have := I.scalar (by simp; omega)
      exact go 0 (by split_ifs <;> simp; omega) this.1 this.2 v
    · exact go 1 (by simp) (I.nonce rfl).1 (I.nonce rfl).2 v

omit rt in
theorem bits2int_take (h : Bytes) : Exec.bits2int C.toParams (h.take C.bytes) = Exec.bits2int C.toParams h := by
  rcases le_total h.length C.bytes with l | l
  · rw [List.take_of_length_le l]
  have b : C.bits ≤ 8 * C.bytes := C.bits_le
  have e : beNat h = beNat (h.take C.bytes) * 2 ^ (8 * (h.length - C.bytes)) + beNat (h.drop C.bytes) := by
    conv_lhs => rw [← List.take_append_drop C.bytes h, beNat_append]
    rw [List.length_drop, pow_mul]; rfl
  have lt := beNat_lt (h.drop C.bytes)
  rw [List.length_drop, show 256 = 2 ^ 8 from rfl, ← pow_mul] at lt
  rw [(Exec.bits2int_spec _ _).2, (Exec.bits2int_spec _ _).2, e, List.length_take, min_eq_left l,
    show 8 * h.length - C.bits = 8 * (h.length - C.bytes) + (8 * C.bytes - C.bits) by omega, pow_add, ← Nat.div_div_eq_div_mul,
    mul_comm (beNat _), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lt, add_zero]

omit rt in
/-- STATUS: of a digest that is longer than a scalar, only the first bytes count. -/
theorem Answer.take {out} : Answer C d k (h.take C.bytes) x y r s ok a out ↔ Answer C d k h x y r s ok a out := by
  have v : ∀ P, Valid C P (h.take C.bytes) r s = Valid C P h r s := fun P => by simp only [Valid, bits2int_take]
  unfold Answer; split <;> simp only [v, bits2int_take]

/-- The functions on the model of the glue (Check/Glue.lean) over the machine of tapeFn, for the pairs of a function and a length of the digest in l.  The model is written by hand;
no theorem ties it to curve.c, and no other theorem rests on this. -/
def OnGlue (C : Curve) (D : Dump) (R : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ a n, (a, n) ∈ l → ∀ (X : Format C.p) (F : List Bool → Calls), X.Rises →
  (∀ π g args k, .app g args k ∈ (D.glueFn a n π).1.body → Means X (ideal C R) ((F π).fn g) k ((D.glueFn a n π).2 g)) →
  ∀ w ι d k h x y r s ok, (∀ g ∈ D.apiGiven n, g.Holds X ι w) → Strings C D.consts ι n d k h x y r s ok a →
    ∃ π ∈ paths (api unit D.consts a n), ∃ ks out, Outcomes ks π ∧ Shows X (((D.glueFn a n π).1.eval (F π) w).take π.length) (testsWant π.length) ks ∧
      Shows X (((D.glueFn a n π).1.eval (F π) w).drop π.length) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out

theorem OnGlue.of {D : Dump} {R : ℕ} (good : D.Ok C R) {l : List (ℕ × ℕ)} (c : l.all fun x => x.1 < 6 && D.glueOk x.1 x.2) : OnGlue C D R l := by
  intro a n m X F le M w ι d k h x y r s ok G I
  have := List.all_eq_true.1 c _ m
  simp only [Bool.and_eq_true, decide_eq_true_eq, Dump.glueOk] at this
  exact api_sound (X := X.weights le) good this.1 this.2 M G I

end NistP.Small
