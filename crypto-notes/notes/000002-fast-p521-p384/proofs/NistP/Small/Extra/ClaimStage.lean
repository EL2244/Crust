import NistP.Small.Extra.Stage
import NistP.Small.Extra.Settled
/-! # check_claim on storage of the caller (statement) -/
namespace NistP.Small.Extra
open Classical Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect Across
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms)
open NistP.SmallBase.Words.Modulus (Gives)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- The words of the curve from front on hold G's public comb. -/
def Public (C : Curve) (D : Dump) (X : Format C.p) (front : ℕ) (xc : List W) : Prop :=
  ∃ ι, HasPublic C D.consts ι 300 C.G ∧ ∀ g ∈ Seam.publicGiven D (fun _ => front) 1, g.Holds (Seam.flat X D.form.limbs) ι xc

def claimStrings : List ℕ := [3, 4, 62, 63, 5, 6]
def oneEntry (D : Dump) : Sum := turnSum "claim" 0 extraWords (6 * D.form.size)
def oneGiven (D : Dump) (front : ℕ) : List Small.Given :=
  (List.range 6).flatMap (fun k => (List.range D.form.size).map fun j => .bytes (curveWords + extraWords + workWords + (D.form.size * k + j)) (claimStrings.getD k 0) j 1) ++ Seam.publicGiven D (fun _ => front) 1
def added : List String := ["total", "large", "shorten"]
/-- P has the three functions of helped, the caller and its constants, and the comb lies within the curve. -/
def oneReady (C : Curve) (D : Dump) (P : Program) (lays : List Lay) (front g : ℕ) : Bool :=
  shortening C D P && added.all (fun f => (helped P).funcs.lookup f == P.funcs.lookup f) && P.funcs.lookup "claim" == some ⟨5, 5, laying lays g claimCall⟩ && (P.funcs.lookup "fastp_check_claim").isSome &&
    layable extraWords lays && (Seam.publicGiven D (fun _ => front) 1).all (·.below curveWords) && (D.comb 0).shape.count < 50

omit rt in
theorem unhelped {P : Program} {Y f args m K} (e : ∀ f ∈ added, (helped P).funcs.lookup f = P.funcs.lookup f) (h : Edge.Call (helped P) Y f args m K) : Edge.Call P Y f args m K := by
  have same (g) : (helped P).funcs.lookup g = P.funcs.lookup g := by
    by_cases c : g ∈ added; · exact e g c
    simp only [added, List.mem_cons, List.not_mem_nil, or_false, not_or] at c
    cases k : P.funcs.lookup "curve.c:shorten" <;> simp [helped, k, List.lookup_cons, beq_false_of_ne c.1, beq_false_of_ne c.2.1, beq_false_of_ne c.2.2]
  have like (n) : ∀ f a, Like (run (helped P) Y n f a) (run P Y n f a) := by
    induction n with
    | zero => exact fun _ _ => Like.stuck'
    | succ n ih => exact fun f _ => Like.run' (same f) (fun _ => rfl) ih
  obtain ⟨r, m', ⟨_, ran⟩, q⟩ := h
  obtain ⟨n, h⟩ := runs_iff.1 ran
  obtain ⟨t, h⟩ := like n f args _ _ _ _ _ _ _ h []
  exact ⟨r, m', ⟨t, runs_iff.2 ⟨n, h⟩⟩, q⟩

/-- The checks pass on the paths l. -/
def OneChecked (D : Dump) (P : Program) (jobs : List Job) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (laws : Trie Law) (A : Atoms) (known : Trie Known) (late : BT)
    (runs : List ℕ) (r : ℕ) (lays : List Lay) (front : ℕ) (l : List (List Bool)) : Prop :=
  Covered inl (asserting P) rules (claimSums D jobs runs r true) (oneEntry D) l (context A le means laws (keyed (infos D runs r)) known) (oneGiven D front) (turnAims 0 extraWords lays late)

/-- STATUS: if the checks pass on groups of paths that cover all, check_claim returns 0 exactly for a true claim, on any storage that holds the words of curve and extra. -/
theorem checks_one {R : ℕ} (ok : D.Ok C R) (far : D.consts.Far C) (bits : C.bits = 384 ∨ C.bits = 521) (root : Rooted C) {B ns P T jobs lanes le r A} {K : Key} {means inl laws known late runs lays front} {groups : List (List (List Bool))}
    (eP : staging B lays ns = P) (hl : le = X.le) (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units (asserting P) T jobs) (hr : T.length = r)
    (L : Lawful T (lanes ++ [(shortAt r, 36, [shortLane C.n])]) means inl laws) (S : Stocked (K.consts false) A known) (e : (claimTrees (K.consts false) (C.gx, C.gy) 13 0).bt A false = late)
    (h : (ready D (asserting P) K runs r && oneReady C D P lays front B.data.length && late.paths.all groups.flatten.contains) = true)
    (v : ∀ l ∈ groups, OneChecked D P jobs le means inl laws A known late runs r lays front l)
    {Y f J control} (O : Obeying runs Y C D R X f J control) : ChecksOne C P Y (Ready C D X lays front (Public C D X front)) := by
  subst eP
  intro m c ex w o i xc xe x lx ⟨me, La, _, lc, ι₀, ⟨tb, t1, t2⟩, pub⟩ Sc
  simp only [Bool.and_eq_true, decide_eq_true_eq, ready, oneReady, List.all_eq_true, List.contains_iff_mem, List.mem_flatten, beq_iff_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨fr, k⟩, low⟩, ⟨⟨⟨⟨⟨sh, same⟩, eg⟩, G₀, ef⟩, fit⟩, inside⟩, few⟩, all⟩ := h
  subst k hr e
  rw [← D.consts_key] at S all v
  have o' := ok.of false
  have sz : D.form.size = C.bytes := o'.size
  obtain ⟨sh, _, es⟩ := shortens_of (R := (R : C.S)) (X := Seam.flat X D.form.limbs) sh Y
  obtain ⟨F, t, G, -, -, hs, op, short⟩ := worldWith (aids := []) _ rfl U (by simpa using U.1) fr O
  simp only [List.map_nil, List.append_nil, List.length_nil, add_zero] at G hs op short
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D runs _)) S rfl hl G
    (List.forall_mem_append.2 ⟨hb F G, List.forall_mem_singleton.2 (by rw [shortAt, short]; exact sh.2)⟩) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O.1 _ hi).1.2 x).1, ((O.1 _ hi).1.2 x).2, ev x⟩⟩
  let ι (h : ℕ) : List ℕ := if h < 300 then values (part C.bytes x (claimStrings.idxOf h)) else ι₀ h
  have ln (q) (hq : q < 6) : (part C.bytes x q).length = C.bytes := by
    have := Nat.mul_le_mul_left C.bytes (Nat.succ_le_of_lt hq)
    simp only [part, List.length_take, List.length_drop, lx]; rw [Nat.mul_succ] at *; omega
  have I : Given C D.consts ι 13 0 [(part C.bytes x 0, part C.bytes x 1), (part C.bytes x 2, part C.bytes x 3)] [] (part C.bytes x 4) (part C.bytes x 5) :=
    ⟨by simp, fun j hj => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega
      exacts [⟨rfl, rfl, ln 0 (by decide), ln 1 (by decide)⟩, ⟨rfl, rfl, ln 2 (by decide), ln 3 (by decide)⟩],
      fun c => absurd rfl c, ⟨⟨rfl, ln 4 (by decide)⟩, rfl, ln 5 (by decide)⟩, ⟨tb, t1, fun j hj => by beta_reduce; simp only [ι]; rw [if_neg (by omega), if_neg (by omega)]; exact t2 j hj⟩, nofun⟩
  have nw : Is #[.ptr o, .ptr c, .ptr ex, .ptr w, .ptr i] (.narrow (.get 3) (.num (8 * workWords))) (.ptr w) := fun _ _ _ _ _ q =>
    Wp.narrow (Is.get (z := .ptr w) 3 rfl nofun _ _ _ _ _ (Wp.num ⟨Sc.work.1.le, Sc.work.2.1.ge, by rwa [← Sc.work.2.1, show ({ w with lo := w.off, hi := w.hi } : Ptr) = w by have := Sc.work.1; cases w; cases this; rfl]⟩))
  refine inverted' (X := X) Sc (me ▸ fit) La eg ef (fun i e h => by simp [staging, List.getElem?_append_right, h])
    (Is.args (.cons ⟨.get 1 rfl, nofun⟩ (.cons ⟨.get 2 rfl, nofun⟩ (.cons ⟨nw, nofun⟩ (.cons ⟨.get 4 rfl, nofun⟩ .nil)))) ⟨rfl, rfl, rfl⟩) fun a y In pw tail head => ?_
  rw [me, lx, ← sz] at In pw ⊢
  rw [me, Nat.zero_add] at tail
  rw [List.drop_zero] at head
  obtain ⟨res, out, j, call, b2, b3, b4⟩ := turn_ways (P := asserting (staging B lays ns)) (Y := Y) (u := oneEntry D) (E := claimTrees D.consts (C.gx, C.gy) 13 0) (given := oneGiven D front) (ι := ι)
    (Q := (· = [[if Holds C x then 0 else 1]])) t
    (List.forall_mem_cons.2 ⟨by
      intro m args x a b c _
      exact (show F.fn (shortAt T.length) = _ from short) ▸ sh.1 m args x a b c nofun, fun u hu => hs u (List.mem_filter.1 hu).1⟩)
    (fun π q => let ⟨l, hl', hπ⟩ := all π q; let ⟨_, mo, c⟩ := v l hl'; ⟨_, V.also (L.inlines G) mo, c π hπ⟩)
    (fun ι' q => ⟨_, verifying_real o' far bits root (ok.writable 2 (by decide)) (a := 13) (by decide) (I.congr few q), rfl⟩) Sc.loaded In pw fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hg
      obtain ⟨q, hq, j, hj, rfl⟩ := hg
      have e2 : ι (claimStrings.getD q 0) = values (part C.bytes x q) := by interval_cases q <;> rfl
      have b6 := Nat.mul_le_mul_left C.bytes (Nat.succ_le_of_lt hq)
      rw [sz] at hj ⊢
      rw [Nat.mul_succ] at b6
      have lj : j < (part C.bytes x q).length := by rwa [ln q hq]
      have e1 : y.getD (curveWords + extraWords + workWords + (C.bytes * q + j)) 0 = .ofNat 64 (part C.bytes x q)[j].toNat := by
        rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, tail, asWords, List.getElem?_map, ← List.getElem?_drop, ← List.getElem?_take_of_lt hj]
        show (Option.map _ (part C.bytes x q)[j]?).getD 0 = _
        rw [List.getElem?_eq_getElem lj]; rfl
      have := (part C.bytes x q)[j].toNat_lt
      simp only [Small.Given.Holds, List.range_one, List.map, Fields, and_true, e2, Nat.add_zero, values, List.getElem?_map, List.getElem?_eq_getElem lj, Option.map_some, Option.getD_some, e1, BitVec.toNat_ofNat]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lj, Option.map_some, Option.getD_some]
      congr 1; omega
    · have a := pub g hg
      have b := inside g hg
      simp only [Seam.publicGiven, List.mem_flatMap, List.mem_map] at hg
      obtain ⟨_, -, j, -, rfl⟩ := hg
      simp only [Small.Given.Holds, Small.Given.below, List.all_eq_true, decide_eq_true_eq] at a b ⊢
      simp only [ι]
      rw [if_neg (by omega), show words y _ = words xc _ from List.map_congr_left fun p hp => by
        rw [← head, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (b p hp)]]
      exact a
  replace b2 := (shows_flat (by simp [byteWant, lowArg])).1 b2
  exact ⟨res, out, j, unhelped same (asserted es call), b2, ⟨by obtain ⟨_, a, e⟩ := b2; have := a.length_eq; have := congrArg List.length (e.trans b3); simp [byteWant] at *; omega,
    _, b3, by split <;> simp [*]⟩, b4⟩

omit rt in
/-- hidings, with G's tables at word front (a search) -/
def hidingsAt (D : Dump) (seam a front : ℕ) (runs : ℕ → Option ℕ) (body : Array (ℕ × Isa.Stmt)) : Array Plot.Claim := (hidings D seam a runs body).map fun c =>
  if c.args == c.res then c else { c with args := c.args.dropLast.map (fun | .n i => .n (i - 72 + front) | x => x) ++ c.args.getLast?.toList }
omit rt in
def oneSurvey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (r : ℕ) (D : Dump) (gen : ℕ × ℕ) (P : Program) (runs : List ℕ) (lays : List Lay) (front : ℕ) (paths : List (List Bool)) : Stocks :=
  Text.survey [.mk hunt (context {} le means .nil (keyed (infos D runs r)) .nil) (·.ok inl 4 means) (oneGiven D front) (pathEnv (asserting P) rules (claimSums D jobs runs r true) (oneEntry D)) (oneEntry D)
    fun look S => (paths, turnAims 0 extraWords lays (BT.of look (verifying (lift (cap S)) D.consts gen 13 0 0)))]

end NistP.Small.Extra
