import Sylvanite.Spec.Final.Defined
import Sylvanite.Proof.Math.Final.PoprfMain
import Sylvanite.Proof.Math.Final.Guess
import Sylvanite.Proof.Math.Final.LawsKey
import Sylvanite.Proof.Math.Final.TransferRefine
/-! Calls on admissible arguments fail only if KeyGen or Blind gives up or a point has no value. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α τ : Type} {H : ∀ q, R q}

theorem serve_proj {G σ σ' : Type} {RG : G → Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
    {h : ∀ q, σ → Comp Q R (RG q × σ)} {h' : ∀ q, σ' → Comp Q R (RG q × σ')} (u : σ → σ')
    (hu : ∀ q s, ((h q s).eval H).map (Prod.map id u) = (h' q (u s)).eval H) (A : M.Adv G RG α) (s)
    (E : σ' → Prop) : Pr ((M.at H e t₀).run (serve h' A (u s))) (fun o => E o.2) =
      Pr ((M.at H e t₀).run (serve h A s)) fun o => E (u o.2) := by
  have := serve_lift (H := H) e t₀ (h := h) (h' := h') (fun s s' => u s = s') (fun q s s' b => by
    rw [← b, ← hu]
    simpa [PMF.map_id] using Lift.of_map ((h q s).eval H) (u := id) (v := Prod.map id u)
      (Φ := fun o o' => o.1 = o'.1 ∧ u o.2 = o'.2) fun _ _ => ⟨rfl, rfl⟩) A (s := s) rfl
  have := Final.Lift.eq_of this (u := fun o => u o.2) (v := Prod.snd) fun _ _ x => x.2
  rw [← Pr_map _ Prod.snd E, ← this, Pr_map]

theorem serve_hazard {G σ : Type} {RG : G → Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
    {h : ∀ q, σ → Comp Q R (RG q × σ)} {w : G → ℕ} {ε : ℝ≥0∞} (I bad : σ → Prop)
    (hI : ∀ q s, I s → ∀ o, May H (h q s) o → I o.2)
    (step : ∀ q s, I s → ¬ bad s → Pr ((h q s).eval H) (fun o => bad o.2) ≤ w q * ε)
    {A : M.Adv G RG α} {n} (hA : Calls A w n) {s} (hs : I s) (hb : ¬ bad s) :
    Pr ((M.at H e t₀).run (serve h A s)) (fun o => bad o.2) ≤ n * ε := by
  have ex : ∀ q s, exec (M := M.at H e t₀) (fun q s => hon (h q s)) (.inr q) s =
      ((h q s.1).eval H).map fun o => (o.1, o.2, s.2) :=
    fun q s => by simp only [exec]; rw [at_hon', PMF.map_comp]; rfl
  rw [at_run, serve_eq_drive, run_drive (M := M.at H e t₀), Pr_map, Pr_map]
  refine run_hazard (v := fun _ => 0) (fun _ s => I s.1) (fun s => bad s.1) ?_ ?_ hA (Cost.zero _)
    (s, t₀) hs hb
  · rintro (q | q) _ s i - o ho
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho; exact .inr i
    · rw [ex] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho; exact .inr (hI q _ i o ho')
  · rintro (q | q) _ s i b
    · refine (pr_eq_zero fun o ho => ?_).le.trans zero_le
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho; exact b
    · rw [ex, Pr_map]; exact step q _ i b

namespace Scheme
variable (S : Scheme Q R Leak) (ok : Bytes → List Bytes → Prop) (tired : Leak → Bool) (L : S.Last)

/-! ### The cores -/

abbrev Blinding := S.CK × Bytes × List Bytes

/-- Blind, with a flag that is set when it gives up. -/
def blinder (q : S.Blinding) (b : Bool) : Comp Q R ((Leak × Option (Bytes × S.St)) × Bool) :=
  (fun r => (r, b || (tired r.1 && r.2.isNone))) <$> S.blind q.1 q.2.1 q.2.2

def TiredCore (M : Model Q R) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (B : M.Adv S.Blinding (fun _ => Leak × Option (Bytes × S.St)) α) qH n,
    Model.Hashes B qH → Calls B (fun _ => 1) n → Pr (M.run (serve (S.blinder tired) B false)) (·.2 = true) ≤ ε qH n

abbrev Claim := (S.SK × Bytes) × Bytes × Bytes

open Classical in
noncomputable def tagJudge : Option S.Claim → Comp Q R Bool
  | some c => if ok c.2.1 (List.replicate S.nOut c.2.2) then
      Prod.snd <$> L.permit (S.ref c.1.1) c.2.1 c.2.2.length else pure true
  | none => pure true

def TagCore (M : Model Q R) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (B : M.Prog (Option S.Claim)) q, B.Cost (Sum.elim M.cost fun _ => 1) q →
    Pr (M.run (B >>= fun c => hon (S.tagJudge ok L c))) (· = false) ≤ ε q

/-- No value at one of the inputs. -/
def Gap (H : ∀ q, R q) (sk : S.SK) (t : Bytes) (xs : List Bytes) : Prop :=
  ∃ x ∈ xs, ∃ l, Gives H (S.evaluate sk t x) (l, none)

structure DefLaws (H : ∀ q, R q) : Prop where
  last : S.LastLaws L H
  loads : S.Loads H
  consistent : S.Consistent H
  blind : ∀ sk pk, S.Honest H sk pk → ∀ l ck, Gives H (S.validate pk (some (S.ref sk))) (l, some ck) →
    ∀ t xs, ok t xs → ¬ S.Gap H sk t xs → ∀ o, May H (S.blind ck t xs) o →
      (o.2 = none → tired o.1) ∧ ∀ req st, o.2 = some (req, st) → ∀ r, May H (S.blindEval sk t req) r →
        ∃ resp, r.2 = some resp ∧ ∀ z, May H (S.finalize st resp) z → z.1.2.isSome

structure Admits : Prop where
  len : ∀ t xs, ok t xs → xs.length = S.nOut
  mem : ∀ t xs, ok t xs → ∀ x ∈ xs, ok t (List.replicate S.nOut x)

/-! ### The run with all events recorded -/

def probe (sk : S.SK) (t : Bytes) : List Bytes → Comp Q R (Option Bytes)
  | [] => pure none
  | x :: xs => S.evaluate sk t x >>= fun r => if r.2.isNone then pure (some x) else probe sk t xs

open Classical in
noncomputable def points : Srv → Option (ℕ × Bytes × List Bytes)
  | .value i t x => if ok t (List.replicate S.nOut x) then some (i, t, [x]) else none
  | .session i t xs _ | .start i t xs => if ok t xs then some (i, t, xs) else none
  | _ => none

noncomputable def search (q : Srv) (s : S.Servers) : Comp Q R (Option S.Claim) :=
  match S.points ok q with
  | some (i, t, xs) => (s.keys.getD i none).elim (pure none) fun k =>
      Option.map (k, t, ·) <$> S.probe k.1 t xs
  | none => pure none

def tiredAt : ∀ q : Srv, q.Ans Leak → Bool
  | .session .., r => r.1[1]?.any tired && r.2.1.isNone
  | .start .., r => r.1[1]?.any tired && r.2.isNone
  | _, _ => false

open Classical in
noncomputable def next (a : Alive) (q : Srv) (r : q.Ans Leak) : Alive :=
  { Alive.grow a q r with failed := a.failed || decide (S.Fails ok a q r) }

structure Full where
  a : Alive := {}
  srv : S.Servers := {}
  lost : Bool := false
  tired : Bool := false
  bad : Option S.Claim := none

open Classical in
noncomputable def full (q : Srv) (s : S.Full) : Comp Q R (q.Ans Leak × S.Full) :=
  S.servers q s.srv >>= fun o => (fun b => (o.1, ⟨S.next ok s.a q o.1, o.2,
    s.lost || decide (q.wKey = 1 ∧ S.Fails ok s.a q o.1), s.tired || tiredAt tired q o.1,
    s.bad.or b⟩)) <$> S.search ok q s.srv

theorem full_proj {β} (q s) (u : q.Ans Leak × S.Full → β) (v : q.Ans Leak × S.Servers → β)
    (h : ∀ o b, u (o.1, ⟨S.next ok s.a q o.1, o.2, s.lost || (by
      classical exact decide (q.wKey = 1 ∧ S.Fails ok s.a q o.1)), s.tired || tiredAt tired q o.1,
      s.bad.or b⟩) = v o) :
    ((S.full ok tired q s).eval H).map u = ((S.servers q s.srv).eval H).map v := by
  simp only [full, eval_bind, eval_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun o => ?_)
  erw [funext (h o)]; exact PMF.map_const ..

variable {S ok tired L}

theorem may_probe (h : S.LastLaws L H) {sk t xs o} (m : May H (S.probe sk t xs) o) :
    (∀ x, o = some x → x ∈ xs ∧ ∃ l, Gives H (S.evaluate sk t x) (l, none)) ∧
      (o = none → ¬ S.Gap H sk t xs) := by
  induction xs with
  | nil => cases may_pure m; simp [Gap]
  | cons x xs ih =>
    obtain ⟨p, -, -, l, -, -, g, -⟩ := h.point sk t x
    obtain ⟨r, hr, m⟩ := may_bind m
    cases may_eq hr g
    split_ifs at m with c
    · cases may_pure m
      exact ⟨by rintro _ ⟨⟩; exact ⟨by simp, l, by simpa using (Option.isNone_iff_eq_none.1 c) ▸ g⟩,
        by simp⟩
    · refine ⟨fun y e => ⟨by simp [((ih m).1 y e).1], ((ih m).1 y e).2⟩, fun e => ?_⟩
      rintro ⟨y, hy, l', g'⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact c (by rw [(Prod.ext_iff.1 (eq_of_pure (g.symm.trans g'))).2]; rfl)
      · exact (ih m).2 e ⟨y, hy, l', g'⟩

variable (S ok) in
def Undef (H : ∀ q, R q) (c : S.Claim) : Prop := S.Honest H c.1.1 c.1.2 ∧
  ok c.2.1 (List.replicate S.nOut c.2.2) ∧ ∃ l, Gives H (S.evaluate c.1.1 c.2.1 c.2.2) (l, none)

variable (S ok) in
structure Inv (H : ∀ q, R q) (s : S.Full) : Prop where
  live : s.a.live = s.srv.keys.map Option.isSome
  honest : ∀ k, some k ∈ s.srv.keys → S.Honest H k.1 k.2
  failed : s.a.failed → s.lost ∨ s.tired ∨ s.bad.isSome
  bad : ∀ c, s.bad = some c → S.Undef ok H c

theorem may_search (h : S.LastLaws L H) {q s b} (m : May H (S.search ok q s) b) {i t xs}
    (p : S.points ok q = some (i, t, xs)) {k} (hk : s.keys.getD i none = some k) :
    b = none → ¬ S.Gap H k.1 t xs := by
  simp only [search, p, hk, Option.elim_some] at m
  obtain ⟨o, m', rfl⟩ := may_map m
  exact fun e => (may_probe h m').2 (by simpa using e)

theorem search_undef (a : S.Admits ok) (h : S.LastLaws L H) {q s c}
    (hs : ∀ k, some k ∈ s.keys → S.Honest H k.1 k.2) (m : May H (S.search ok q s) (some c)) :
    S.Undef ok H c := by
  unfold search at m
  split at m
  swap; · cases may_pure m
  rename_i i t xs p
  rcases hk : s.keys.getD i none with _ | k <;> rw [hk] at m
  · cases may_pure m
  obtain ⟨_ | x, m', e⟩ := may_map m <;> cases e
  obtain ⟨hx, g⟩ := (may_probe h m').1 x rfl
  refine ⟨hs k (by
    rw [List.getD_eq_getElem?_getD] at hk
    rcases e : s.keys[i]? with _ | o <;> rw [e] at hk <;> cases hk
    exact List.mem_of_getElem? e), ?_, g⟩
  cases q <;> simp only [points, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at p <;> obtain ⟨o, rfl, rfl, rfl⟩ := p
  · cases List.mem_singleton.1 hx; exact o
  all_goals exact a.mem _ _ o _ hx

theorem key_of_live {s : S.Servers} {i} (h : (s.keys.map Option.isSome).getD i false) :
    ∃ k, s.keys[i]? = some (some k) := by
  rcases e : s.keys[i]? with _ | _ | k <;> simp [e] at h ⊢

theorem may_request (h : S.DefLaws ok tired L H) {sk pk} (hk : S.Honest H sk pk) {t xs}
    (o : ok t xs) (g : ¬ S.Gap H sk t xs) {r} (m : May H (S.request sk pk t xs) r) :
    (r.2 = none → r.1[1]?.any tired) ∧ ∀ req st, r.2 = some (req, st) →
      ∀ r, May H (S.blindEval sk t req) r →
        ∃ resp, r.2 = some resp ∧ ∀ z, May H (S.finalize st resp) z → z.1.2.isSome := by
  obtain ⟨l, ck, v, -⟩ := h.loads sk pk hk
  obtain ⟨a, ha, m'⟩ := may_bind m
  cases may_eq ha v
  obtain ⟨b, hb, rfl⟩ := may_map m'
  exact h.blind sk pk hk l ck v t xs o g b hb

theorem inv_full (hS : S.Fresh) (a : S.Admits ok) (h : S.DefLaws ok tired L H) (q s)
    (i : S.Inv ok H s) (o) (m : May H (S.full ok tired q s) o) : S.Inv ok H o.2 := by
  obtain ⟨o, mo, m'⟩ := may_bind m
  obtain ⟨b, mb, rfl⟩ := may_map m'
  clear m m'
  have same : q.wKey = 0 → o.2.keys = s.srv.keys := fun e => by
    rcases early_keys (ks := fun _ => none) (S.early_none ▸ mo) with c | c
    exacts [c.2, by omega]
  have K : (S.next ok s.a q o.1).live = o.2.keys.map Option.isSome ∧
      ∀ k, some k ∈ o.2.keys → S.Honest H k.1 k.2 := by
    cases q with
    | key src =>
      obtain ⟨⟨_ | seed, s'⟩, h1, h2⟩ := may_bind mo
      · cases may_pure h2
        have e : s'.keys = _ := (newSeed_keys h1).1
        simp only [next, Alive.grow, e, i.live]
        exact ⟨by simp, fun k hk => i.honest k (by simpa using hk)⟩
      · obtain ⟨k, h3, h4⟩ := may_bind h2
        cases may_pure h4
        have e : s'.keys = _ := (newSeed_keys h1).1
        simp only [next, Alive.grow, e, i.live]
        refine ⟨by simp, fun k' hk => (List.mem_append.1 hk).elim (i.honest k') fun e => ?_⟩
        have hs : seed ∈ S.seed.support := by
          rcases hS.newSeed (H := H) src s.srv with e | ⟨ν, e⟩ <;> rw [May, e] at h1 <;> simp at h1
          simpa using h1.1
        exact ⟨seed, hs, k.1, by rw [show (k.1, some (k'.1, k'.2)) = k from
          Prod.ext rfl (List.mem_singleton.1 e)]; exact h3⟩
    | _ => rw [same rfl]; exact ⟨i.live, i.honest⟩
  refine ⟨K.1, K.2, fun f => ?_, fun c e => ?_⟩
  swap
  · rcases hb : s.bad with _ | c' <;> simp only [hb, Option.or] at e
    · exact search_undef a h.last i.honest (e ▸ mb)
    · cases e; exact i.bad _ hb
  simp only [next, Bool.or_eq_true, decide_eq_true_eq] at f ⊢
  rcases f with f | f
  · rcases i.failed f with c | c | c
    exacts [.inl (.inl c), .inr (.inl (.inl c)), .inr (.inr (by
      rcases hb : s.bad with _ | _ <;> simp_all))]
  by_cases hb : b.isSome
  · exact .inr (.inr (by cases s.bad <;> simp [hb]))
  have hb : b = none := by simpa using hb
  have gap : ∀ {i t xs k}, S.points ok q = some (i, t, xs) → s.srv.keys[i]? = some (some k) →
      ¬ S.Gap H k.1 t xs := fun p e => may_search h.last mb p (by simp [e]) hb
  cases q with
  | key src => exact .inl (.inr ⟨rfl, f⟩)
  | value j t x =>
    obtain ⟨k, e⟩ := key_of_live (i.live ▸ f.1)
    simp only [servers, onKey, e] at mo
    obtain ⟨_, mo', rfl⟩ := may_map mo
    obtain ⟨r, mr, rfl⟩ := may_map mo'
    obtain ⟨p, -, -, l, -, -, g, -⟩ := h.last.point k.1 t x
    cases may_eq mr g
    exact absurd ⟨x, by simp, l, by rw [← show _ = none from f.2.2]; exact g⟩
      (gap (if_pos f.2.1) e)
  | session j t xs shown =>
    obtain ⟨k, e⟩ := key_of_live (i.live ▸ f.1)
    simp only [servers, onKey, e] at mo
    obtain ⟨_, mo', rfl⟩ := may_map mo
    obtain ⟨r, mr, rfl⟩ := may_map mo'
    clear mo mo'
    obtain ⟨⟨l, _ | ⟨req, st⟩⟩, m1, mo⟩ := may_bind mr <;>
      have y := may_request h (i.honest k (List.mem_of_getElem? e)) f.2.1 (gap (if_pos f.2.1) e) m1
    · cases may_pure mo
      exact .inr (.inl (.inr (by simpa [tiredAt] using y.1 rfl)))
    obtain ⟨⟨l₂, r'⟩, m2, m4⟩ := may_bind mo
    obtain ⟨resp, e2, z⟩ := y.2 req st rfl _ m2
    cases e2
    obtain ⟨w, m3, m5⟩ := may_bind m4
    cases may_pure m5
    have := z w m3
    rcases f.2.2 with c | ⟨c, d⟩
    · cases c
    · simp only [c, if_true] at d; rw [d] at this; cases this
  | start j t xs =>
    obtain ⟨k, e⟩ := key_of_live (i.live ▸ f.1)
    simp only [servers, onKey, e] at mo
    obtain ⟨_, m0, m2⟩ := may_bind mo
    obtain ⟨r, m1, rfl⟩ := may_map m0
    cases may_pure m2
    have y := may_request h (i.honest k (List.mem_of_getElem? e)) f.2.1 (gap (if_pos f.2.1) e) m1
    have c : r.2 = none := by simpa using f.2.2
    exact .inr (.inl (.inr (by simpa [tiredAt, c] using y.1 c)))
  | _ => exact f.elim

/-! ### The three events -/

variable (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) {A : M.Adv Srv (Srv.Ans Leak) α}

theorem lost_le (hS : S.Fresh) {u} (hA : Calls A Srv.wKey u) :
    Pr ((M.at H e t₀).run (serve (S.full ok tired) A {})) (·.2.lost = true) ≤
      u * Pr (S.make.eval H) (·.2 = none) := by
  have lab : ∀ {src s o}, May H (S.newSeed src s) o → ∀ l, l ∈ o.2.labels ↔ l ∈ src.toList ++ s.labels := by
    rintro (_ | ⟨j, l⟩) s o m l' <;> simp only [newSeed] at m
    · obtain ⟨_, -, rfl⟩ := may_map m; simp
    split_ifs at m with c
    · cases may_pure m; simpa using fun e => e ▸ c
    · obtain ⟨_, -, m'⟩ := may_bind m
      obtain ⟨_, -, rfl⟩ := may_map m'; simp
  refine serve_hazard e t₀ (fun s : S.Full => ∀ l, l ∈ s.srv.labels ↔ l ∈ s.a.labels) (·.lost = true)
    (fun q s i o m => ?_) (fun q s i b => ?_) hA (by simp) (by simp)
  · obtain ⟨o, mo, m'⟩ := may_bind m
    obtain ⟨b, -, rfl⟩ := may_map m'
    cases q with
    | key src =>
      obtain ⟨⟨seed, s'⟩, h1, h2⟩ := may_bind mo
      have : o.2.labels = s'.labels := by
        rcases seed with _ | seed
        · cases may_pure h2; rfl
        · obtain ⟨_, -, h3⟩ := may_bind h2
          cases may_pure h3; rfl
      intro l
      simpa [this, next, Alive.grow, ← i] using lab h1 l
    | start =>
      obtain ⟨_, m0, m2⟩ := may_bind mo
      cases may_pure m2
      simpa [next, Alive.grow, onKey_state m0] using i
    | finish =>
      simp only [servers] at mo
      split at mo
      · obtain ⟨_, -, rfl⟩ := may_map mo; exact i
      · cases may_pure mo; exact i
    | _ => simp only [servers] at mo; rw [onKey_state mo]; exact i
  classical
  rw [← Pr_map _ (fun o : q.Ans Leak × S.Full => o.2.lost) (· = true), S.full_proj ok tired q s _
    (fun o => s.lost || decide (q.wKey = 1 ∧ S.Fails ok s.a q o.1)) fun _ _ => by congr, Pr_map]
  simp only [b, Bool.false_or, decide_eq_true_eq]
  cases q with
  | key src =>
    simp only [Srv.wKey, Nat.cast_one, one_mul, true_and, Fails]
    by_cases c : ∀ l ∈ src, l ∉ s.a.labels
    swap; · exact (pr_eq_zero fun _ _ h => c h.1).le.trans zero_le
    rcases hS.newSeed (H := H) src s.srv with e | ⟨ν, e⟩
    · rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed] at e
      · cases e
      · rw [if_neg (by rw [i]; exact c _ rfl)] at e; cases e
    simp only [servers, make, eval_bind, e, eval_coin, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine Pr_bind_le _ _ _ fun s' _ => le_of_eq ?_
    simp only [pr_bind_ex]
    refine congrArg _ (funext fun seed => ?_)
    rw [pr_eq_ex]
    refine congrArg _ (funext fun k => ?_)
    have c' : ∀ a b, src = some (a, b) → (a, b) ∉ s.a.labels := fun _ _ e => c _ e
    simp [pr_eq_ex, ex_pure, and_iff_right c']
  | _ => simp [Srv.wKey, Pr_false]

variable (S) in
/-- Validate, then Blind through the oracle. -/
def askBlind (k : S.SK × Bytes) (t : Bytes) (xs : List Bytes) :
    M.Adv S.Blinding (fun _ => Leak × Option (Bytes × S.St)) (List Leak × Option (Bytes × S.St)) := do
  let (l₀, ck) ← alone (hon (S.validate k.2 (some (S.ref k.1))))
  let some ck := ck | pure ([l₀], none)
  (fun r => ([l₀, r.1], r.2)) <$> call (RG := fun _ => Leak × Option (Bytes × S.St)) (ck, t, xs)

variable (S) in
/-- The rest of a session. -/
def rest (sk : S.SK) (t : Bytes) (o : List Leak × Option (Bytes × S.St)) :
    Comp Q R (List Leak × Option Bytes × Option Bytes × Option (List Bytes)) := do
  let some (req, st) := o.2 | pure (o.1, none, none, none)
  let (l₂, resp) ← S.blindEval sk t req
  let some resp := resp | pure (o.1 ++ [l₂], some req, none, none)
  let ((l₃, out), _) ← S.finalize st resp
  pure (o.1 ++ [l₂, l₃], some req, some resp, out)

variable (S) in
noncomputable def outer : ∀ q : Srv, S.Servers →
    M.Adv S.Blinding (fun _ => Leak × Option (Bytes × S.St)) (q.Ans Leak × S.Servers)
  | .session i t xs shown, s => match s.keys[i]? with
    | some (some k) => S.askBlind k t xs >>= fun o => alone (hon ((fun r =>
        ((r.1, r.2.1, r.2.2.1, if shown then r.2.2.2 else none), s)) <$> S.rest k.1 t o))
    | _ => pure (([], none, none, none), s)
  | .start i t xs, s => match s.keys[i]? with
    | some (some k) => (fun o => ((o.1, o.2.map Prod.fst),
        { s with sessions := s.sessions ++ [o.2.map Prod.snd] })) <$> S.askBlind k t xs
    | _ => pure (([], none), { s with sessions := s.sessions ++ [none] })
  | q, s => alone (hon (S.servers q s))

variable (S tired) in
noncomputable def weary (q : Srv) (s : S.Servers × Bool) : Comp Q R (q.Ans Leak × S.Servers × Bool) :=
  (fun o => (o.1, o.2, s.2 || tiredAt tired q o.1)) <$> S.servers q s.1

theorem serve_askBlind (k t xs b) : serve (S.blinder tired) (S.askBlind (M := M) k t xs) b =
    hon ((fun o => (o, b || (o.1[1]?.any tired && o.2.isNone))) <$> S.request k.1 k.2 t xs) := by
  simp only [askBlind, request, serve_bind, serve_alone, bind_map_left, _root_.map_bind, hon_bind]
  congr 1; funext ⟨l, ck⟩
  rcases ck with _ | ck
  · exact congrArg (fun b => Comp.pure (_, b)) (by simp)
  · simp [blinder]

theorem session_rest (sk pk t xs) :
    S.session sk pk t xs = S.request sk pk t xs >>= S.rest sk t := by
  unfold session; congr 1

theorem serve_outer (q) (s : S.Servers × Bool) : (fun o => (o.1.1, o.1.2, o.2)) <$>
    serve (S.blinder tired) (S.outer (M := M) q s.1) s.2 = hon (S.weary tired q s) := by
  have z : ∀ b : Bool, (b || ((([] : List Leak)[1]?).any tired && true)) = b := by simp
  have f : ∀ a b : Bool, (s.2 || (a && false)) = (s.2 || (b && false)) := by simp
  cases q with
  | session i t xs shown =>
    rcases e : s.1.keys[i]? with _ | _ | k <;> simp only [outer, weary, servers, onKey, e]
    iterate 2 exact congrArg (fun b => Comp.pure (_, _, b)) (z _).symm
    simp only [serve_bind, serve_askBlind, serve_alone, session_rest, hon_map, hon_bind,
      bind_map_left, _root_.map_bind, Functor.map_map]
    congr 1; funext ⟨l, o⟩
    rcases o with _ | ⟨req, st⟩
    · rfl
    simp only [rest, hon_bind, _root_.map_bind]
    congr 1; funext ⟨l₂, r⟩
    rcases r with _ | r
    · exact congrArg (fun b => Comp.pure (_, _, b)) (f ..)
    simp only [hon_bind, _root_.map_bind]
    congr 1; funext _
    exact congrArg (fun b => Comp.pure (_, _, b)) (f ..)
  | start i t xs =>
    rcases e : s.1.keys[i]? with _ | _ | k <;> simp only [outer, weary, servers, onKey, e]
    iterate 2 exact congrArg (fun b => Comp.pure (_, _, b)) (z _).symm
    simp only [serve_map, serve_askBlind, hon_map, hon_bind, bind_map_left, _root_.map_bind,
      Functor.map_map]
    refine congrArg (Comp.bind _) (funext fun ⟨_, o⟩ => ?_)
    cases o <;> rfl
  | _ => simp [outer, weary, tiredAt]

variable {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ}
  (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (b : SrvBound A qH qK qU qE qF qV qS qN)

/-- The hash queries of the servers and clients. -/
abbrev allWork (cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN : ℕ) : ℕ :=
  (cKey + 1) * qK + cKey * qU + cEval * qE + cVal * qF + cVal * qV +
    (cLoad + cBlind + cEval + cFin) * qS + cFin * qN

include b in
theorem calls_all : Calls A (wAll cKey cLoad cBlind cEval cFin cVal)
    (allWork cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN) :=
  ((((((b.key.smul _).add (b.upkeep.smul _)).add (b.eval.smul _)).add (b.value.smul _)).add
    (b.check.smul _)).add (b.session.smul _)).add (b.finish.smul _)

include hC b in
theorem outer_bound : Model.Hashes (wrap S.outer A {})
    (qH + allWork cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN) ∧
    Calls (wrap S.outer A {}) (fun _ => 1) qS := by
  have h1 : ∀ k t xs, Model.Hashes (S.askBlind (M := M) k t xs) cLoad := fun k t xs =>
    (Hashes.hon (hC.validate ..)).bind (m := 0) fun ⟨_, o⟩ => by
      cases o
      exacts [Hashes.pure .., (Hashes.call _).map _]
  have h2 : ∀ k t xs, Calls (S.askBlind (M := M) k t xs) (fun _ => 1) 1 := fun k t xs =>
    Cost.bind' (m := 1) (Calls.alone _ _) (fun ⟨_, o⟩ => by
      cases o
      exacts [Calls.pure .., (Calls.call (fun _ => 1) _).map _]) le_rfl
  have h3 : ∀ sk t o, (S.rest sk t o).QBound (cEval + cFin) := by
    rintro sk t ⟨l, _ | ⟨req, st⟩⟩
    · exact .pure ..
    refine (hC.blindEval ..).bind ?_
    rintro ⟨_, _ | r⟩
    exacts [.pure .., (hC.finalize ..).bind (m := 0) fun _ => .pure ..]
  refine ⟨Hashes.wrap (fun q s => ?_) b.hash (calls_all b) _, Calls.wrap (fun q s => ?_) b.session _⟩
  · cases q with
    | session =>
      simp only [outer]; split
      · exact ((h1 ..).bind fun _ => Hashes.hon ((h3 ..).map _)).mono
          (by simp [wAll, Srv.wSession]; omega)
      · exact Hashes.pure ..
    | start =>
      simp only [outer]; split
      · exact ((h1 ..).map _).mono (by simp [wAll, Srv.wSession]; omega)
      · exact Hashes.pure ..
    | _ => exact Hashes.hon (servers_cost hC _ _)
  · cases q with
    | session =>
      simp only [outer]; split
      exacts [(h2 ..).bind (m := 0) fun _ => Calls.alone _ _, Calls.pure ..]
    | start =>
      simp only [outer]; split
      exacts [(h2 ..).map _, Calls.pure ..]
    | _ => exact Calls.alone _ _

include hC b in
theorem cost_full (a : S.Admits ok) : (serve (S.full ok tired) A {}).Cost (Sum.elim M.cost fun _ => 1)
    (qH + (allWork cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN +
      (cVal * qF + cVal * S.nOut * qS))) := by
  have p : ∀ sk t xs, (S.probe sk t xs).QBound (cVal * xs.length) := fun sk t xs => by
    induction xs with
    | nil => exact .pure ..
    | cons x xs ih =>
      refine (hC.evaluate ..).bind' (m := cVal * xs.length) (fun r => ?_) (by simp [mul_add]; omega)
      split_ifs
      exacts [.pure .., ih]
  refine cost_serve (w := fun q => wAll cKey cLoad cBlind cEval cFin cVal q +
    (cVal * q.wValue + cVal * S.nOut * q.wSession))
    (fun q (s : S.Full) => (servers_cost hC q s.srv).bind fun _ => Cost.map ?_ _) b.hash
    ((calls_all b).add ((b.value.smul cVal).add (b.session.smul (cVal * S.nOut)))) _
  unfold search
  split
  swap; · exact .pure ..
  rename_i i t xs h
  rcases s.srv.keys.getD i none with _ | k
  · exact .pure ..
  refine ((p ..).map _).mono ?_
  cases q <;> simp only [points, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨o, rfl, rfl, rfl⟩ := h
  · simp [Srv.wValue]
  all_goals simp [Srv.wSession, a.len _ _ o]

/-- The point as a claim for `ZeroCore`. -/
def zeroClaim (c : Option S.Claim) : List ((Bytes × Bytes) × List (Bytes × Bytes)) :=
  c.toList.map fun c => ((c.1.2, S.ref c.1.1), [c.2])

theorem undef_cases (h : S.DefLaws ok tired L H) {c} (u : S.Undef ok H c) :
    Gives H (every ((zeroClaim (some c)).map fun c => (!·) <$> S.undefined L c)) false ∨
      Gives H (S.tagJudge ok L (some c)) false := by
  obtain ⟨⟨sk, pk⟩, t, x⟩ := c
  obtain ⟨hk, o, l, g⟩ := u
  obtain ⟨-, -, -, -, l', _ | _, -, p, -⟩ := h.last.point sk t x
  · exact .inr (by simp only [tagJudge, if_pos o, Gives, eval_map, p, PMF.pure_map])
  obtain ⟨l₀, ck, v, r⟩ := h.loads sk pk hk
  obtain ⟨s, hs, l₁, m⟩ := hk
  have f := h.consistent s hs l₁ sk pk m t x
  rw [g, PMF.pure_map] at f
  refine .inl ?_
  simp [Gives, zeroClaim, every_cons, every, undefined, show _ = _ from v, r, show _ = _ from p, f,
    PMF.pure_map]

theorem real_failing (A : M.Adv Srv (Srv.Ans Leak) α) : S.real (S.failing ok A) true =
    Pr (M.run (serve (fun q (s : Alive × S.Servers) =>
      (fun o => (o.1, S.next ok s.1 q o.1, o.2)) <$> S.servers q s.2) A ({}, {})))
      (·.2.1.failed = true) := by
  rw [real, failing, serve_map, serve_wrap_of _ _ (fun q (s : Alive × S.Servers) =>
    (fun o => (o.1, S.next ok s.1 q o.1, o.2)) <$> S.servers q s.2) fun q s => by
      simp [watch, next]]
  simp only [run_map', ← pr_true_eq, Pr_map]

include hC b in
theorem failing_le' {okH} (hM : M.Pointwise okH) (hS : S.Fresh) (a : S.Admits ok)
    (h : ∀ H, okH H → S.DefLaws ok tired L H) {εK εB εZ} {εT : ℝ≥0∞}
    (hK : Pr (M.run (hon S.make)) (·.2 = none) ≤ εK) (hB : S.TiredCore tired M εB)
    (hZ : S.ZeroCore M L εZ) (hT : Pr (M.run (((·.2.bad) <$> serve (S.full ok tired) A {}) >>=
      fun c => hon (S.tagJudge ok L c))) (· = false) ≤ εT) {W : ℕ}
    (hW : W = qH + allWork cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN) {W' : ℕ}
    (hW' : W' = qH + (allWork cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN +
      (cVal * qF + cVal * S.nOut * qS))) :
    S.real (S.failing ok A) true ≤ qK * εK + εB W qS + (εZ W' 1 1 + εT) := by
  let B : M.Prog (Option S.Claim) := (·.2.bad) <$> serve (S.full ok tired) A {}
  have cB : B.Cost _ W' := hW' ▸ (cost_full hC b a).map _
  have h1 : S.real (S.failing ok A) true ≤
      Pr (M.run (serve (S.full ok tired) A {})) (·.2.lost = true) +
      Pr (M.run (serve (S.full ok tired) A {})) (·.2.tired = true) +
      Pr (M.run (serve (S.full ok tired) A {})) (·.2.bad.isSome) := by
    rw [real_failing]
    refine le_trans ((hM.pr_le (c' := serve (S.full ok tired) A {}) (ε := 0)
      (E' := fun o => (o.2.lost = true ∨ o.2.tired = true) ∨ o.2.bad.isSome)
      fun H o _ e t => ?_).trans_eq (add_zero _)) ((Pr_or ..).trans (add_le_add (Pr_or ..) le_rfl))
    rw [← at_serve H e t, ← at_serve H e t, add_zero]
    refine (serve_proj (H := H) e t (h := S.full ok tired) (fun s => (s.a, s.srv))
      (fun q s => ?_) A {} (·.1.failed = true)).le.trans (Pr_mono _ fun x hx f => or_assoc.2 ?_)
    · rw [eval_map]; exact S.full_proj ok tired q s _ _ fun _ _ => rfl
    · exact (serve_inv (H := H) e t (S.Inv ok H) (inv_full hS a (h H o)) A
        ⟨rfl, by simp, by simp, by simp⟩ x hx).failed f
  refine h1.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · refine ((hM.pr_le_mul (c' := hon S.make) (E' := (·.2 = none)) (a := qK) (ε := 0)
      fun H _ _ e t => ?_).trans_eq (add_zero _)).trans (by gcongr)
    rw [at_run_hon, add_zero, ← at_serve H e t]
    exact lost_le e t hS b.key
  · refine le_trans ?_ (hB _ _ _ (hW ▸ (outer_bound hC b).1) (outer_bound hC b).2)
    rw [serve_wrap_of _ _ _ serve_outer, run_map', Pr_map]
    refine (hM.pr_le (ε := 0) fun H _ _ e t => ?_).trans_eq (add_zero _)
    rw [← at_serve H e t, ← at_serve H e t, add_zero]
    refine (serve_proj (H := H) e t (h := S.full ok tired) (fun s => (s.srv, s.tired))
      (fun q s => ?_) A {} (·.2 = true)).ge
    rw [weary, eval_map]; exact S.full_proj ok tired q s _ _ fun _ _ => rfl
  refine le_trans ?_ (add_le_add (hZ (alone (zeroClaim <$> B)) W' 1 1 (.alone (cB.map _))) hT)
  simp only [serve_alone, bind_map_left, B]
  refine (hM.pr_le_add (ε := 0) fun H o _ e t => ?_).trans_eq (add_zero _)
  have k : ∀ c : Option S.Claim, (zeroClaim c).length ≤ 1 ∧ ((zeroClaim c).map (·.2.length)).sum ≤ 1 := by
    rintro (_ | c) <;> simp [zeroClaim]
  simp only [k, and_self, if_true]
  rw [at_run_bind_hon, at_run_bind_hon, add_zero, pr_bind_ex, pr_bind_ex, ← ex_add, pr_eq_ex]
  refine ex_mono _ fun x hx => ?_
  split_ifs with c
  swap; · exact zero_le
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 c
  rw [← at_serve H e t] at hx
  rcases undef_cases (h H o) ((serve_inv (H := H) e t (S.Inv ok H) (inv_full hS a (h H o)) A
    ⟨rfl, by simp, by simp, by simp⟩ x hx).bad c hc) with g | g <;> rw [hc, g]
  · exact le_add_right (by simp)
  · exact le_add_left (by simp)

include hC b in
/-- **Liveness** on fresh seeds. -/
theorem failing_le {okH} (hM : M.Pointwise okH) (hS : S.Fresh) (a : S.Admits ok)
    (h : ∀ H, okH H → S.DefLaws ok tired L H) {εK εB εZ εT}
    (hK : Pr (M.run (hon S.make)) (·.2 = none) ≤ εK) (hB : S.TiredCore tired M εB)
    (hZ : S.ZeroCore M L εZ) (hT : S.TagCore ok L M εT) {W : ℕ}
    (hW : W = qH + allWork cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN) {W' : ℕ}
    (hW' : W' = qH + (allWork cKey cLoad cBlind cEval cFin cVal qK qU qE qF qV qS qN +
      (cVal * qF + cVal * S.nOut * qS))) :
    S.real (S.failing ok A) true ≤ qK * εK + εB W qS + (εZ W' 1 1 + εT W') :=
  failing_le' hC b hM hS a h hK hB hZ (hT _ _ (hW' ▸ (cost_full hC b a).map _)) hW hW'

end Scheme
end Sylvanite.Final
