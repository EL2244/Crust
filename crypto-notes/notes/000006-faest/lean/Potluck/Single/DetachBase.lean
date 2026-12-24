import Potluck.Single.Defs
import Faest.Proof.EufAux
import Faest.Proof.AvgReg
/-! Detaching `H₃` and `H₇`: the rest of the scheme reads neither, and one fresh signing query. -/
namespace Faest.Single.Detach
open Prog hiding pure bind
variable {C : Ctx} {α β : Type} {m : Nat}

/-- The program flips no coins, and all its queries satisfy `P`. -/
def Det (P : Query → Prop) : Prog (RO m) α → Prop
  | .pure _ => True
  | .unif _ _ => False
  | .query q k => P q ∧ ∀ r, Det P (k r)

theorem det_pure {P} (a : α) : Det (m := m) P (.pure a) := trivial

theorem Det.bind {P} {p : Prog (RO m) α} {f : α → Prog (RO m) β} (h : Det P p) (hf : ∀ a, Det P (f a)) :
    Det P (p.bind f) := by
  induction p with
  | pure a => exact hf a
  | unif n k _ => exact False.elim h
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem Det.mono {P P' : Query → Prop} {p : Prog (RO m) α} (h : Det P p) (hP : ∀ q, P q → P' q) : Det P' p := by
  induction p with
  | pure a => trivial
  | unif n k _ => exact False.elim h
  | query q k ih => exact ⟨hP _ h.1, fun r => ih r (h.2 r)⟩

theorem det_mapList {P} {f : α → Prog (RO m) β} (h : ∀ a, Det P (f a)) (l : List α) : Det P (mapList f l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun _ => ih.bind fun _ => det_pure _

def Other (q : Query) : Prop := q.tag ≠ .H3 ∧ q.tag ≠ .H7

theorem Det.noH7 {p : Prog (RO m) α} (h : Det Other p) : AtMost (S := RO m) (fun q : Query => q.tag = .H7) p 0 := by
  induction p with
  | pure a => trivial
  | unif n k _ => exact False.elim h
  | query q k ih =>
    exact atMost_query.2 ⟨fun e => absurd (of_decide_eq_true e) h.1.2, fun r => (ih r (h.2 r)).mono (Nat.zero_le _)⟩

theorem det_hash (t : Tag) (inp n) (h : t ≠ .H3 ∧ t ≠ .H7 := by decide) : Det Other (C.hash t inp n) :=
  ⟨h, fun _ => trivial⟩

theorem det_digest (pk msg) : Det Other (C.digest pk msg) := det_hash .H20 _ _
theorem det_label (pk) : Det Other (C.label pk) := det_hash .Hlbl _ _
theorem det_h5 (iv e l) : Det Other (C.h5 iv e l) := det_hash .H5 _ _

theorem det_uhash (iv) : Det Other (C.uhash iv) := by
  unfold Ctx.uhash; split
  · trivial
  · exact det_hash .H0 _ _

theorem det_hashComs (l) : Det Other (C.hashComs l) :=
  (det_mapList (fun _ => det_hash .H1 _ _) _).bind fun _ => det_hash .H1 _ _

theorem det_preSign (k pk r iv) : Det Other (C.preSign k pk r iv) := by
  unfold Ctx.preSign
  simp only [bind_eq, pure_eq]
  exact (det_label _).bind fun _ => (det_hash .H4 _ _).bind fun _ => (det_uhash _).bind fun _ =>
    (det_hashComs _).bind fun _ =>
    (det_mapList (fun _ => (det_h5 _ _ _).bind fun _ => (det_h5 _ _ _).bind fun _ => det_pure _) _).bind fun _ =>
    (det_hash .H21 _ _).bind fun _ => (det_hash .H22 _ _).bind fun _ => det_pure _

theorem det_grind (ch2 a mu fuel ctr) : Det Other (C.grind' ch2 a mu fuel ctr) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ n ih =>
    rw [Ctx.grind']
    refine (det_hash .H23 _ _).bind fun _ => ?_
    split
    · trivial
    · exact ih _

theorem det_finish (p mu) : Det Other (C.finish p mu) := by
  unfold Ctx.finish Ctx.challenge
  simp only [bind_eq, pure_eq]
  exact (det_grind _ _ _ _ _).bind fun _ => det_pure _

theorem det_reconstruct (iv uh δ coms nodes c cm) : Det Other (C.reconstruct iv uh δ coms nodes c cm) := by
  unfold Ctx.reconstruct
  simp only [bind_eq, pure_eq]
  exact (det_hashComs _).bind fun _ => (det_mapList (fun _ => det_h5 _ _ _) _).bind fun _ => det_pure _

theorem det_verify (pk msg σ) : Det Other (C.verify' pk msg σ) := by
  unfold Ctx.verify'
  simp only [bind_eq, pure_eq]
  refine (det_digest _ _).bind fun _ => (det_label _).bind fun _ => (det_hash .H4 _ _).bind fun _ => ?_
  split
  · trivial
  refine (det_uhash _).bind fun _ => ?_
  split
  · trivial
  exact (det_reconstruct _ _ _ _ _ _ _).bind fun _ => (det_hash .H21 _ _).bind fun _ =>
    (det_hash .H22 _ _).bind fun _ => (det_hash .H23 _ _).bind fun _ => det_pure _

/-! ### Two caches that agree where a program reads -/

def Agree (P : Query → Prop) (c c' : Cache m) : Prop := ∀ q, P q → c.lookup q = c'.lookup q

theorem lockstep {P} {p : Prog (RO m) α} (hp : Det P p) {c d : Cache m} (h : Agree P c d) {f g : α × Cache m → Rat}
    (hfg : ∀ a c' d', Agree P c' d' → Ext c c' → (∀ q, ¬ P q → c'.lookup q = c.lookup q) → evalIn c' p = some a →
      f (a, c') ≤ g (a, d')) : wp p c f ≤ wp p d g := by
  induction p generalizing c d with
  | pure a => exact hfg a c d h (Ext.refl c) (fun _ _ => rfl) rfl
  | unif n k _ => exact False.elim hp
  | query q k ih =>
    have e : ∀ c f, wp (.query q k) c f = wp (ask (S := RO m) q) c fun r => wp (k r.1) r.2 f :=
      fun c f => wp_bind (ask (S := RO m) q) k c f
    have ev : ∀ (c' : Cache m) x, c'.lookup q = some x → evalIn c' (.query q k) = evalIn c' (k x) :=
      fun c' x hx => by simp only [evalIn, hx, Option.bind_some]
    rw [e, e]
    cases hq : c.lookup q with
    | some x =>
      rw [wp_ask_hit hq, wp_ask_hit ((h q hp.1).symm.trans hq)]
      exact ih x (hp.2 x) h fun a c' d' h1 h2 h3 h4 => hfg a c' d' h1 h2 h3 ((ev c' x (h2 _ _ hq)).trans h4)
    | none =>
      rw [wp_ask_miss hq, wp_ask_miss ((h q hp.1).symm.trans hq)]
      refine avg_mono fun x => ih x (hp.2 x) (c := (q, x) :: c) (d := (q, x) :: d) (fun q' hq' => ?_)
        fun a c' d' h1 h2 h3 h4 => hfg a c' d' h1 ((Ext.cons hq x).trans h2)
          (fun q' hq' => (h3 q' hq').trans (lookup_cons_ne (fun e => hq' (by rw [e]; exact hp.1)) _ _))
          ((ev c' x (h2 _ _ (lookup_cons_self _ _ _))).trans h4)
      by_cases e : q' = q
      · rw [e, lookup_cons_self, lookup_cons_self]
      · rw [lookup_cons_ne e, lookup_cons_ne e]; exact h q' hq'

/-! ### The points that only the real signer reads -/

variable (k : C.Key) (pk : PK C.P)

def q3 (x : C.Mu × C.Key) : Query := ⟨.H3, toBits C.vid ++ C.zH3 pk.x k x.1 x.2⟩

/-- `L` lists the secret inputs `s` of `H₇`. -/
def Open (L : List C.Mu) (q : Query) : Prop :=
  (∀ x, q ≠ q3 k pk x) ∧ (q.tag = .H7 → ofBits (2 * C.P.lam) q.inp ∉ L)

/-- The values of `s` in the queries to `H₇`. -/
def seeds (c : Cache C.P.M) : List C.Mu := (c.filter fun e => e.1.tag = .H7).map fun e => ofBits _ e.1.inp

def body (mu : C.Mu) (r : C.Key) (iv : BitVec 128) : Prog C.O (Option (Signature C.P)) :=
  (C.preSign k pk r iv).bind fun p => C.finish p mu

def signPost (x : C.Mu × C.Key) : Prog C.O (Option (Signature C.P)) :=
  (C.hash .H3 (toBits C.vid ++ C.zH3 pk.x k x.1 x.2) (3 * C.P.lam)).bind fun rs =>
  (C.hash .H7 (toBits (rs.extractLsb' C.P.lam (2 * C.P.lam)) ++ toBits x.1) 128).bind fun iv =>
  body k pk x.1 (rs.extractLsb' 0 _) iv

theorem sign_eq (msg rho) : C.sign' k pk msg rho = (C.digest pk msg).bind fun mu => signPost k pk (mu, rho) := by
  simp only [Ctx.sign', signPost, body, bind_eq]

variable {k pk}

theorem det_body (mu r iv) : Det Other (body k pk mu r iv) := (det_preSign _ _ _ _).bind fun _ => det_finish _ _

theorem Det.toOpen {p : Prog C.O α} (h : Det Other p) (L) : Det (Open k pk L) p :=
  h.mono fun _ hq => ⟨fun _ e => hq.1 (congrArg Query.tag e), fun e => absurd e hq.2⟩

theorem not_open_q3 (L x) : ¬ Open k pk L (q3 k pk x) := fun h => h.1 x rfl

theorem q3_inj {x y} (h : q3 k pk x = q3 k pk y) : x = y := by
  have := Ctx.zH3_inj (C := C) (List.append_cancel_left (Query.mk.inj h).2)
  exact Prod.ext this.2.1 this.2.2

theorem guess_q3 (x) : k ∈ guessOf C (q3 k pk x) := by
  simp only [guessOf, q3, ite_true, List.mem_singleton]
  rw [← List.drop_drop, drop_toBits_append, Ctx.parse_zH3]

theorem mem_seeds {c : Cache C.P.M} {q a} (h : c.lookup q = some a) (ht : q.tag = .H7) :
    ofBits (2 * C.P.lam) q.inp ∈ seeds c :=
  List.mem_map.2 ⟨(q, a), List.mem_filter.2 ⟨mem_of_lookup h, decide_eq_true ht⟩, rfl⟩

theorem seeds_mono {c c' : Cache C.P.M} (h : c <:+ c') {s} (hs : s ∈ seeds c) : s ∈ seeds c' :=
  ((h.sublist.filter _).map _).subset hs

theorem le_of_eq_le {a b c : Rat} (h : a = b) (h' : b ≤ c) : a ≤ c := h ▸ h'

theorem wp_hash_miss {c : Cache C.P.M} {t inp} (h : c.lookup ⟨t, inp⟩ = none) (n f) :
    wp (C.hash t inp n) c f = avg fun a : C.Ans => f (a.setWidth n, (⟨t, inp⟩, a) :: c) := by
  rw [Ctx.hash, wp_bind, wp_ask_miss h]; rfl

/-- A signing query on a new pair `(μ, ρ)` has uniform `r`, `s` and `iv_pre`, unless `s` was seen before. -/
theorem fresh_le (hP : Ctx.ParamsOK C.P) {L} {c d : Cache C.P.M} (h : Agree (Open k pk L) c d) {x}
    (hx : c.lookup (q3 k pk x) = none) {f : Option (Signature C.P) × Cache C.P.M → Rat}
    (g : Option (Signature C.P) × Cache C.P.M → C.Mu → Rat) (hf : ∀ r, f r ≤ 1)
    (hbad : ∀ s r, s ∈ L ∨ s ∈ seeds r.2 → 1 ≤ g r s)
    (hok : ∀ s σ c' d', Agree (Open k pk (s :: L)) c' d' → Ext c c' →
      (∀ y, y ≠ x → c'.lookup (q3 k pk y) = c.lookup (q3 k pk y)) → evalIn c' (signPost k pk x) = some σ →
      f (σ, c') ≤ g (σ, d') s) :
    wp (signPost k pk x) c f ≤ avg fun r => avg fun iv => wp (body k pk x.1 r iv) d fun y => avg (g y) := by
  have hl := hP.lam_ge
  have e1 : (avg fun r => avg fun iv => wp (body k pk x.1 r iv) d fun y => avg (g y)) =
      avg fun p : C.Key × C.Mu => avg fun iv => wp (body k pk x.1 p.1 iv) d fun y => g y p.2 := by
    rw [avg_prod]
    refine avg_congr fun r => ?_
    simp only [wp_avg_comm]
    exact avg_comm _
  have e2 := (Reg.extract2 (m := 3 * C.P.lam) 0 C.P.lam C.P.lam (2 * C.P.lam) (by omega) (by omega)).comp
    (Reg.setWidth (m := C.P.M) (n := 3 * C.P.lam) (by unfold Params.M; omega))
  rw [e1, ← e2]
  conv => lhs; rw [signPost, wp_bind, wp_hash_miss hx]
  refine avg_mono fun a => ?_
  dsimp only
  generalize hs : (a.setWidth (3 * C.P.lam)).extractLsb' C.P.lam (2 * C.P.lam) = s
  by_cases hb : s ∈ L ∨ s ∈ seeds d
  · exact Rat.le_trans (wp_le _ _ hf) (le_avg fun iv =>
      le_expect_on (run_suffix _ d) fun r hr => hbad s r (hb.imp id (seeds_mono hr.1)))
  have n3 : ∀ y, (⟨.H7, toBits s ++ toBits x.1⟩ : Query) ≠ q3 k pk y := fun y e => nomatch (Query.mk.inj e).1
  have h7 : ((q3 k pk x, a) :: c).lookup ⟨.H7, toBits s ++ toBits x.1⟩ = none := by
    rw [lookup_cons_ne (n3 x), h _ ⟨n3, fun _ hm => hb (.inl (by simpa using hm))⟩]
    cases e : d.lookup ⟨.H7, toBits s ++ toBits x.1⟩ with
    | none => rfl
    | some v => exact absurd (.inr (by simpa using mem_seeds e rfl)) hb
  rw [wp_bind, ← Reg.setWidth (m := C.P.M) (n := 128) (by unfold Params.M; omega)]
  refine le_of_eq_le (wp_hash_miss h7 128 _) (avg_mono fun b => ?_)
  dsimp only
  refine lockstep ((det_body _ _ _).toOpen (k := k) (pk := pk) (s :: L)) (fun q hq => ?_) fun σ c' d' h1 h2 h3 h4 => ?_
  · rw [lookup_cons_ne (fun e => hq.2 (by rw [e]) (by simp [e])), lookup_cons_ne (hq.1 x)]
    exact h q ⟨hq.1, fun e hm => hq.2 e (List.mem_cons_of_mem _ hm)⟩
  · have x1 := (Ext.cons h7 b).trans h2
    refine hok s σ c' d' h1 ((Ext.cons hx a).trans x1) (fun y hy => ?_) ?_
    · rw [h3 _ (not_open_q3 _ y), lookup_cons_ne (n3 y).symm, lookup_cons_ne fun e => hy (q3_inj e)]
    · subst hs
      unfold signPost
      exact evalIn_bind_eq_some.2 ⟨_, Ctx.evalIn_hash.2 ⟨a, x1 _ _ (lookup_cons_self _ _ _), rfl⟩,
        evalIn_bind_eq_some.2 ⟨_, Ctx.evalIn_hash.2 ⟨b, h2 _ _ (lookup_cons_self _ _ _), rfl⟩, h4⟩⟩

end Faest.Single.Detach
