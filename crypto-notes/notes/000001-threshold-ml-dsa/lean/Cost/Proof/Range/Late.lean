import Cost.Proof.Range.LateParts
import Cost.Proof.Range.Early
/-! # The steps vouch, request, open and answer, and the host -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open ShortLived (charge worst dec steered)
open Cost.Nilas (ex_then ex_if ex_pure ex_keep code_pair code_some sized_of_code via_if via_opt via_then size_nat vec_size pad_size drawn)
open Short (ev_both run_tag tagIs)
variable {F : Form} {V : View F} {W : ℕ} {y : Fees} {E : Library} {v : Val} {c : Code} {m : ℕ}

abbrev tidy : Rep (Plan V.G) := fun π w => w = code π ∧ Tidy π.deal
abbrev brief (W i : ℕ) : Rep (Request V.G) := fun r w => w = code r ∧ Brief W i r
theorem plan_of {p : Process V.G} (h : Ev E v p (process W) c m) : Ev E v p.plan (maybe tidy) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 6) :=
  (ev_plan h).as fun _ u => u.1 ▸ maybe_code u.2
theorem request_of {p : Process V.G} {i b c' m'} (h : Ev E v p (process W) c m) (h' : Ev E v i (sized b) c' m') :
    Ev E v (p.req i) (maybe (brief W i)) (ap .get (.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) c) c') (m + m' + 2 * b + 12) :=
  have ⟨_, _, _, u, _⟩ := (ev_req h).out
  ((ev_get ((ev_req h).as fun _ u => u.1) h').as fun _ e => e ▸ maybe_code (u.2 i)).le (by omega)
variable (s : State V.G) (κ : Fin F.U) (l : Fin F.N) (a : Rho × Mat)
theorem vouch_eq (ops terms) : act s κ l a (.vouch ops terms) = (s.proc κ l).plan.elim (pure (none, s)) fun π =>
    if s.HoldsPlan κ l π ∧ (s.proc κ l).t = none then pads κ π none ops >>= fun o => o.elim (pure (none, s)) fun pad =>
      pure (some (), { s.put κ l { s.proc κ l with t := some (π.sum - pad.1) } with
        vouched := (l, F.pre ++ (PK.of a (π.sum - pad.1)).encode ++ V.suf.getD terms) :: s.vouched }) else pure (none, s) := by
  simp only [act, V.spec]
  cases (s.proc κ l).plan with
  | none => rfl
  | some π => exact if_congr Iff.rfl (congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)) rfl
theorem request_eq (i msg sum) : act s κ l a (.request i msg sum) = (s.proc κ l).plan.elim (pure (none, s)) fun π =>
    (s.proc κ l).t.elim (pure (none, s)) fun t => if ¬ π.size ≤ i ∧ (s.proc κ l).req i = none then
      digest needHash (PK.of a t) msg >>= fun mu => pure (some (), s.put κ l { s.proc κ l with req := update (s.proc κ l).req i (some ⟨msg, mu, sum⟩) })
      else pure (none, s) := by
  simp only [act, not_le]
  cases (s.proc κ l).plan <;> cases (s.proc κ l).t <;> rfl
theorem open_eq (i) : act s κ l a (.open i) = (s.proc κ l).plan.elim (pure (none, s)) fun π => ((s.proc κ l).req i).elim (pure (none, s)) fun r =>
    if s.HoldsRequest κ l π i r then (some ·, s) <$> call (Need.openings κ π (some (i, r)) l) else pure (none, s) := by
  simp only [act]
  cases (s.proc κ l).plan <;> cases (s.proc κ l).req i <;> rfl
def charging (π : Plan V.G) (i : ℕ) (r : Request V.G) (ops : Fin V.G.D → Fin 17 → Fq) : Step V.G (Option (Vec 5 Fq) × State V.G) :=
  pads κ π (some i) ops >>= fun o => o.elim (pure (none, s)) fun pad =>
    challengeOf needHash r.mu (steered F.r.R a.2 (dec (r.sum - pad.2))) >>= fun x =>
      if ∀ j, ({ s.proc κ l with known := update (s.proc κ l).known i (some x.2) } : Process V.G).load 0 j ≤ V.G.B * 2 ^ 32 then
        respond (s.put κ l { s.proc κ l with known := update (s.proc κ l).known i (some x.2) }) κ l π i x.2 else pure (none, s)
theorem answer_eq (i ops) : act s κ l a (.answer i ops) = (s.proc κ l).plan.elim (pure (none, s)) fun π => ((s.proc κ l).req i).elim (pure (none, s)) fun r =>
    if s.HoldsRequest κ l π i r then ((s.proc κ l).known i).elim (charging s κ l a π i r ops) (respond s κ l π i) else pure (none, s) := by
  simp only [act, charging]
  cases (s.proc κ l).plan <;> cases (s.proc κ l).req i
  exacts [rfl, rfl, rfl, if_congr Iff.rfl (congrArg (Option.elim _ · _) (congrArg (Prog.bind _) (funext fun o => congrArg (Option.elim o _)
    (funext fun pad => congrArg (Prog.bind _) (funext fun x => if_congr Iff.rfl rfl rfl))))) rfl]
variable {s κ l a} [h : Roomy F]
/-- The input of a step: the code of (κ, l), the code of the fields, the world and the state. -/
abbrev given (κ : Fin F.U) (l : Fin F.N) (x u w : Val) : Val := pair (pair (code (κ, l)) x) (pair u w)
include h
theorem basics {x u w : Val} (hu : world a u) (hs : full V W s w) : Ev lib (given κ l x u w) s (full V W) (.comp .snd .snd) 3 ∧
    Ev lib (given κ l x u w) (κ, l) (sized 523) (.comp .fst .fst) 3 ∧ Ev lib (given κ l x u w) a world (.comp .fst .snd) 3 :=
  ⟨rd _ _ hs, rd _ _ ⟨rfl, size_pair κ l⟩, rd _ _ hu⟩
theorem holds_of {π i r c₁ c₂ c₃ c₄ c₅ m₁ m₂ m₃ m₄ m₅ b} (e : (s.proc κ l).plan = some π) (e' : (s.proc κ l).req i = some r)
    (h₁ : Ev E v (κ, l) (sized 523) c₁ m₁) (h₂ : Ev E v π tidy c₂ m₂) (h₃ : Ev E v i (sized b) c₃ m₃) (h₄ : Ev E v r (brief W i) c₄ m₄)
    (h₅ : Ev E v s (full V W) c₅ m₅) : Ev E v (s.HoldsRequest κ l π i r) (sized 2)
      (.comp (echoed_made F).code (.pair c₁ (.pair c₂ (.pair (.pair c₃ c₄) c₅)))) (m₁ + m₂ + m₃ + m₄ + m₅ + 2 ^ 39 + 5) :=
  (((h₁.two (h₂.two ((h₃.two h₄).two h₅))).comp fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, z, e₃, ⟨_, _, e₄, p₃, p₄⟩, p₅⟩ => by
    obtain ⟨rfl, -⟩ := p₁; obtain ⟨rfl, t⟩ := p₂; obtain ⟨rfl, -⟩ := p₃; obtain ⟨rfl, br⟩ := p₄; subst e₁ e₂ e₃ e₄
    exact (echoed_made F).spec E W s z κ l π i r p₅ t br).test ⟨fun g => ⟨e, e', g⟩, fun g => g.2.2⟩).le (by omega)
theorem ex_pads {π o ops c₁ c₂ c₃ c₄ m₁ m₂ m₃ m₄} (h₁ : Ev lib v (κ, l) (sized 523) c₁ m₁) (h₂ : Ev lib v π tidy c₂ m₂) (h₃ : Ev lib v o asCode c₃ m₃)
    (h₄ : Ev lib v ops asCode c₄ m₄) (ho : ∀ i ∈ o, i < 2 ^ 13) : Ex lib 0 (stepPort V.G W y) v ((pads κ π o ops).via (lift V.G)) (maybe (covered F.r.b))
      (.comp (pads_made F).code (.pair (.comp .fst c₁) (.pair c₂ (.pair c₃ c₄)))) (m₁ + m₂ + m₃ + m₄ + 43 * y.φ + 2 ^ 28 + 2 ^ 26 + 6) :=
  (Ex.from ((Nilas.code_fst (h₁.as fun _ u => u.1)).two (h₂.two (h₃.two h₄))) fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, p₄⟩ => by
    obtain ⟨rfl, t⟩ := p₂; subst e₁ e₂ e₃ p₁ p₃ p₄
    exact (pads_made F).spec W y κ π o ops t ho).mono (fun _ _ => id) (by omega)
theorem ex_respond {π i x c₁ c₂ c₃ c₄ c₅ m₁ m₂ m₃ m₄ m₅ b} (h₁ : Ev lib v (κ, l) (sized 523) c₁ m₁) (h₂ : Ev lib v π tidy c₂ m₂) (h₃ : Ev lib v i (sized b) c₃ m₃)
    (h₄ : Ev lib v x ball c₄ m₄) (h₅ : Ev lib v s (full V W) c₅ m₅) (hi : i < 2 ^ 13) :
    Ex lib 0 (stepPort V.G W y) v ((respond s κ l π i x).via (lift V.G)) (left' V W)
      (.comp (respond_made F).code (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ c₅))))) (m₁ + m₂ + m₃ + m₄ + m₅ + y.ψ + 2 ^ 31 + 5) :=
  (Ex.from (h₁.two (h₂.two (h₃.two (h₄.two h₅)))) fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, z, w, e₄, p₄, p₅⟩ => by
    obtain ⟨rfl, -⟩ := p₁; obtain ⟨rfl, t⟩ := p₂; obtain ⟨rfl, -⟩ := p₃; subst e₁ e₂ e₃ e₄
    exact (respond_made F).spec W y s w κ l π i x z p₅ t hi p₄).mono (fun _ _ => id) (by omega)
/-- The steps that each of the four requests may take. -/
def lateFee (W : ℕ) (y : Fees) : ℕ := 43 * y.φ + y.ψ + 2 * toll y.γ (W + 2 ^ 15) + 2 ^ 40 + 2 ^ 6 * W
variable (F) in
theorem vouch_made : Made 15000 fun c => ∀ {V : View F} W y a u (s : State V.G) w κ l ops terms, (code terms).size ≤ W → world a u → full V W s w →
    Ex lib 0 (stepPort V.G W y) (given κ l (code (ops, terms)) u w) ((act s κ l a (.vouch ops terms)).via (lift V.G)) (left' V W) c (lateFee W y) := by
  have hq : wd q ≤ 25 := by decide +kernel
  apply Exists.intro
  refine ⟨fun {V} W y a u s w κ l ops terms ht hu hs => ?_, ?_⟩
  · obtain ⟨S, K, A⟩ := basics (κ := κ) (l := l) (x := code (ops, terms)) hu hs
    have P := ev_proc S K
    rw [vouch_eq]
    exact Ex.mono (via_opt (plan_of P) (fun _ => Nilas.via_pure (deny S)) fun π e =>
      via_if (ev_and ((ev_left K _).via ((rd (r := asCode) .snd 1 π.ok.1).two (ev_left S _)) fun _ _ p ⟨_, z, e, p', p''⟩ => by
          subst e; rw [p.1, show _ = code π.a from p']; exact (holdsPlan_made F).spec lib W s z κ l π.a p'' π.ok.2) (ev_none (ev_left (ev_key P) _)))
        (fun _ => via_then (ex_pads (ev_left K _) (ev_snd π.ok) Nilas.code_none (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl) nofun) fun o =>
          via_opt (ev_snd o.ok) (fun _ => Nilas.via_pure (deny (ev_left (ev_left S _) _))) fun pad _ => by
            let v₂ := pair (pair (pair (given κ l (code (ops, terms)) u w) π.w) o.w) pad.w
            have sum : Ev lib v₂ π.a.sum (vec 6) _ _ := (rd (r := asCode) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) (.comp .snd (.comp .fst .fst))) 13
              (show π.w.snd.snd.snd.snd = code π.a.sum by rw [π.ok.1]; rfl)).comp fun _ e => e ▸ loadSix.spec lib _
            exact ex_keep (sum.via (rd (.comp .fst .snd) 3 pad.ok.1) ((subMod q hq).spec lib _ _)) fun t ht' => Nilas.via_pure (by
              have up {α} {x : α} {r c m} (h : Ev lib (given κ l (code (ops, terms)) u w) x r c m) := ev_left (ev_left (ev_left (ev_left h π.w) o.w) pad.w) t
              have T : Ev lib (pair v₂ t) (π.a.sum - pad.a.1) (vec 6) _ _ := ev_snd ht'
              have tail : Ev lib (given κ l (code (ops, terms)) u w) (V.suf.getD terms) (sized (W + 2 ^ 12)) _ _ := Ev.caseOption (fun o : Option Bytes => o.getD terms) (r := sized (2 ^ 12))
                (S.comp (c' := .comp .snd (.comp .fst (.comp .snd .snd))) fun _ u => ⟨_, 7, rfl, by
                  have a := u.2.2.2.2.1; have b := u.2.2.2.2.2
                  rw [a]; cases e : V.suf <;> rw [e] at b
                  exacts [rfl, ⟨rfl, rfl, le_trans (Nat.le_succ_of_le (Nat.le_add_left _ _)) b⟩], le_rfl⟩)
                ((rd (r := sized (W + 2 ^ 12)) (x := terms) (.comp .snd (.comp .snd .fst)) 5 ⟨rfl, ht.trans (Nat.le_add_right ..)⟩))
                fun z => (ev_snd z.ok).as fun _ => sized_le (Nat.le_add_left ..)
              have str := ((up A).via T (keyOf_made.spec lib _ _)).via (up tail) ((string_made F.pre h.out.2.2.2.2.2.2.2.2.2).spec lib (W + 2 ^ 12) _ _)
              have key := sized_of_code (b := W + 2 ^ 12 + 2 ^ 15 + 9) (code_pair (Nilas.code_snd ((up K).as fun _ u => u.1)) (str.as fun _ u => u.1)) (by
                have ⟨_, _, _, z, _⟩ := str.out; have := z.1 ▸ z.2; have := size_party l
                change (code l).size + (code (F.pre ++ (PK.of a (π.a.sum - pad.a.1)).encode ++ V.suf.getD terms)).size + 1 ≤ _; omega)
              have put := ev_put (up S) (up K) (set_key (code_some (T.store (N := 6 * 256))) (up P))
              let new := (l, F.pre ++ (PK.of a (π.a.sum - pad.a.1)).encode ++ V.suf.getD terms)
              have add := ((up S).comp (c' := .comp .snd .snd) (r' := fun x z => asSet x z ∧ told V z.fst) (e' := s.vouched) fun _ u => ⟨_, 3, rfl, u.2.2, le_rfl⟩).op .put
                (z := new :: s.vouched) (r'' := fun x z => asSet x z ∧ told V z.fst) (k := 2 * (W + 2 ^ 12 + 2 ^ 15 + 9)) (key.two (ev_true trivial)) fun t _ ht ⟨k, b, e, hk, hb⟩ => by
                  subst e
                  refine ⟨⟨fun x => ?_, by change told V (t.put k.path b).fst; rw [hk.1]; exact ht.2⟩, Nat.mul_le_mul_left 2 hk.2⟩
                  change (t.put k.path b).get _ = _
                  rw [hk.1, get_put, hb.1]
                  by_cases e : x = new
                  · rw [e, if_pos rfl]; exact congrArg code (by simp)
                  · rw [if_neg fun u => e (code_inj u)]; exact (ht.1 x).trans (congrArg code (by simp [e]))
              exact grant (rd (.num 0) 1 rfl) (by decide) ((put.via add (g := .pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) .snd))
                fun _ _ p p' => ⟨_, 11, rfl, ⟨p.1, p.2.1, p'⟩, le_rfl⟩))))
        fun _ => Nilas.via_pure (deny (ev_left S _))) (fun _ _ => id) (by unfold lateFee; norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem request_made : Made 8000 fun c => ∀ {V : View F} W y a u (s : State V.G) w κ l i msg sum, (code i).size ≤ W → (code msg).size ≤ W → world a u → full V W s w →
    Ex lib 0 (stepPort V.G W y) (given κ l (code (i, msg, sum)) u w) ((act s κ l a (.request i msg sum)).via (lift V.G)) (left' V W) c (lateFee W y) := by
  apply Exists.intro
  refine ⟨fun {V} W y a u s w κ l i msg sum hi hm hu hs => ?_, ?_⟩
  · obtain ⟨S, K, A⟩ := basics (κ := κ) (l := l) (x := code (i, msg, sum)) hu hs
    have P := ev_proc S K
    have I : Ev lib (given κ l (code (i, msg, sum)) u w) i (sized W) _ _ := rd (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, hi⟩
    have M : Ev lib (given κ l (code (i, msg, sum)) u w) msg (sized W) _ _ := rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, hm⟩
    have Z : Ev lib (given κ l (code (i, msg, sum)) u w) sum asCode _ _ := rd (.comp .snd (.comp .snd (.comp .snd .fst))) 7 rfl
    have n := (ranges (F := F)).2.2.2.2.2.2.1
    rw [request_eq]
    exact Ex.mono (via_opt (plan_of P) (fun _ => Nilas.via_pure (deny S)) fun π e =>
      via_opt ((ev_left (ev_key P) π.w).as (r' := maybe fun t z => z = code t ∧ True) fun _ u => u ▸ maybe_code fun _ _ => trivial)
        (fun _ => Nilas.via_pure (deny (ev_left S _))) fun t _ => by
        have up {α} {x : α} {r c m} (h : Ev lib (given κ l (code (i, msg, sum)) u w) x r c m) := ev_left (ev_left h π.w) t.w
        have size := (rd (E := lib) (v := pair (pair (given κ l (code (i, msg, sum)) u w) π.w) t.w) (r := asCode) (.comp .snd .fst) 3 π.ok.1).comp
          fun _ e => e ▸ (size_made F).spec lib π.a
        have T := (ev_snd (E := lib) (v := pair (given κ l (code (i, msg, sum)) u w) π.w) (r := asCode) t.ok.1).comp fun _ e => e ▸ loadSix.spec lib t.a
        exact via_if (ev_and (ev_not (ev_le size (up I))) (ev_none (ev_get ((up (ev_req P)).as fun _ u => u.1) (up I))))
          (fun g => via_then (x := digest needHash (PK.of a t.a) msg) (Ex.from (((up A).via T (keyOf_made.spec lib _ _)).two (up M))
            fun _ ⟨_, _, e, p, p'⟩ => e ▸ digest_code.spec V.G W y W (W + 2 ^ 15) _ _ _ _ p p' (by omega)) fun mu =>
              Nilas.via_pure (grant (rd (.num 0) 1 rfl) (by decide) (ev_put (ev_left (up S) _) (ev_left (up K) _) (set_req
                ((ev_update ((ev_left (up (ev_req P)) mu.w).as fun _ u => u.1) (ev_left (up I) _) (code_some (x := (⟨msg, mu.a, sum⟩ : Request V.G))
                  ((code_pair ((ev_left (up M) _).as fun _ u => u.1) (code_pair (rd .snd 1 mu.ok.1.1) (ev_left (up Z) _))).as fun _ => id))).as fun _ z => ⟨z, fun j r hr => by
                    by_cases x : j = i
                    · subst x; rw [update_self] at hr; cases hr
                      exact ⟨lt_of_lt_of_le (not_le.1 g.1) ((min_le_left ..).trans (n.trans (by decide))), hm, mu.ok.2⟩
                    · rw [update_of_ne x] at hr; exact (hs.2.1 (κ, l)).2.2.2.2.1.2 j r hr⟩)
                (ev_left (up P) _)))))
          fun _ => Nilas.via_pure (deny (up S))) (fun _ _ => id) (by unfold lateFee; norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem open_made : Made 6000 fun c => ∀ {V : View F} W y a u (s : State V.G) w κ l i, (code i).size ≤ W → world a u → full V W s w →
    Ex lib 0 (stepPort V.G W y) (given κ l (code i) u w) ((act s κ l a (.open i)).via (lift V.G)) (left' V W) c (lateFee W y) := by
  apply Exists.intro
  refine ⟨fun {V} W y a u s w κ l i hi hu hs => ?_, ?_⟩
  · obtain ⟨S, K, A⟩ := basics (κ := κ) (l := l) (x := code i) hu hs
    have P := ev_proc S K
    have I : Ev lib (given κ l (code i) u w) i (sized W) _ _ := rd (.comp .snd .fst) 3 ⟨rfl, hi⟩
    have fee (π x) : (stepPort V.G W y).fee (.openings κ π x l) = y.ψ := rfl
    rw [open_eq]
    exact Ex.mono (via_opt (plan_of P) (fun _ => Nilas.via_pure (deny S)) fun π e =>
      via_opt (ev_left (request_of P I) π.w) (fun _ => Nilas.via_pure (deny (ev_left S _))) fun r e' => by
        have up {α} {x : α} {r' c m} (h : Ev lib (given κ l (code i) u w) x r' c m) := ev_left (ev_left h π.w) r.w
        have Pl : Ev lib (pair (pair (given κ l (code i) u w) π.w) r.w) π.a tidy _ _ := rd (.comp .snd .fst) 3 π.ok
        have ask := (code_pair (Nilas.code_fst ((up K).as fun _ u => u.1)) (code_pair (Pl.as fun _ u => u.1) (code_pair (code_some (code_pair ((up I).as fun _ u => u.1)
          (rd .snd 1 r.ok.1))) (Nilas.code_snd ((up K).as fun _ u => u.1))))).tag 6 (y := ())
          (r' := fun _ w => w = needed (.openings κ π.a (some (i, r.a)) l) ∧ w.size ≤ 2 ^ 30 + W + 31000) fun z e => by
            subst e
            have := size_session κ; have := size_plan π.a; have := size_nat r.ok.2.1; have := size_party l; have := size_request r.ok.2
            exact ⟨rfl, by
              change Nat.size 6 + 1 + ((code κ).size + ((code π.a).size + ((Nat.size 1 + 1 + ((code i).size + (code r.a).size + 1) + 1) + (code l).size + 1) + 1) + 1) + 1 ≤ _
              norm_num [size_log] at *; omega⟩
        exact via_if (holds_of e e' (up K) Pl (up I) (ev_snd r.ok) (up S)) (fun _ => by
          rw [Common.via_map, Common.via_call]
          exact (Ex.mapBy (ex_step ask ⟨π.ok.2, fun x hx => by cases hx; exact r.ok.2⟩) fun o =>
            grant (rd .snd 1 o.ok.1) ((size_ops (F := F) _).trans (by decide)) (ev_left (up S) _)).mono (n' := y.ψ + 2 ^ 31 + W) (fun _ _ => id) (by
              rw [fee]; norm_num [size_log]; omega)) fun _ => Nilas.via_pure (deny (up S))) (fun _ _ => id) (by unfold lateFee; norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem answer_made : Made 36000 fun c => ∀ {V : View F} W y a u (s : State V.G) w κ l i ops, (code i).size ≤ W → world a u → full V W s w →
    Ex lib 0 (stepPort V.G W y) (given κ l (code (i, ops)) u w) ((act s κ l a (.answer i ops)).via (lift V.G)) (left' V W) c (lateFee W y) := by
  obtain ⟨-, hb, hR, hB, -⟩ := small (F := F)
  apply Exists.intro
  refine ⟨fun {V} W y a u s w κ l i ops hi hu hs => ?_, ?_⟩
  · obtain ⟨S, K, A⟩ := basics (κ := κ) (l := l) (x := code (i, ops)) hu hs
    have P := ev_proc S K
    have I : Ev lib (given κ l (code (i, ops)) u w) i (sized W) _ _ := rd (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, hi⟩
    have O : Ev lib (given κ l (code (i, ops)) u w) ops asCode _ _ := rd (.comp .snd (.comp .snd .fst)) 5 rfl
    have t := toll_mono y.γ (show 2 ^ 13 ≤ W + 2 ^ 15 by omega)
    rw [answer_eq]
    exact Ex.mono (via_opt (plan_of P) (fun _ => Nilas.via_pure (deny S)) fun π e =>
      via_opt (ev_left (request_of P I) π.w) (fun _ => Nilas.via_pure (deny (ev_left S _))) fun r e' => by
        let v₁ := pair (pair (given κ l (code (i, ops)) u w) π.w) r.w
        have up {α} {x : α} {r' c m} (h : Ev lib (given κ l (code (i, ops)) u w) x r' c m) := ev_left (ev_left h π.w) r.w
        have Pl : Ev lib v₁ π.a tidy _ _ := rd (.comp .snd .fst) 3 π.ok
        have I' : Ev lib v₁ i (sized 14) _ _ := (up I).as fun _ u => ⟨u.1, u.1 ▸ size_nat r.ok.2.1⟩
        have Kn := (up (ev_known P)).as fun _ u => u.1
        have mu : Ev lib v₁ r.a.mu (sized 514) _ _ := sized_of_code (rd (.comp .fst (.comp .snd .snd)) 5
          (show r.w.snd.fst = code r.a.mu by rw [r.ok.1]; rfl)) (show (code r.a.mu).size = 514 by rw [bytes_size, r.ok.2.2.2]).le
        have sum : Ev lib v₁ r.a.sum (Nilas.pad F.r.b) _ _ := Nilas.pad_of (rd (.comp .snd (.comp .snd .snd)) 5 (show r.w.snd.snd = code r.a.sum by rw [r.ok.1]; rfl))
        have fresh : Ex lib 0 (stepPort V.G W y) v₁ ((charging s κ l a π.a i r.a ops).via (lift V.G)) (left' V W) _ _ :=
          via_then (ex_pads (up K) Pl (code_some (I'.as fun _ u => u.1)) (up O) fun j hj => by cases hj; exact r.ok.2.1) fun o =>
            via_opt (ev_snd o.ok) (fun _ => Nilas.via_pure (deny (ev_left (up S) _))) fun pad _ => by
              have up' {α} {x : α} {r' c m} (h : Ev lib v₁ x r' c m) := ev_left (ev_left h o.w) pad.w
              have w1 := (up' (up A)).via ((up' sum).via (rd (.comp .snd .snd) 3 pad.ok.2) ((subMod _ (Nilas.wd_pad' hb)).spec lib _ _))
                ((Nilas.steered_made hb hR).spec lib _ _)
              exact via_then (x := challengeOf needHash r.a.mu (steered F.r.R a.2 (dec (r.a.sum - pad.a.2)))) (r := drawn)
                (Ex.from ((up' mu).two w1) fun _ ⟨_, _, e, p, p'⟩ => e ▸ challenge_code.spec V.G W y _ _ _ _ p p') fun x =>
                ex_keep ((Short.cos_made.spec lib _).via (ev_snd x.ok) fun s t s' t' => Short.charge_made.spec lib _ s t s' t'.1 t'.2) fun d hd => by
                  have up₃ {α} {z : α} {r' c m} (h : Ev lib v₁ z r' c m) := ev_left (ev_left (up' h) x.w) d
                  have X : Ev lib (pair (pair (pair (pair v₁ o.w) pad.w) x.w) d) x.a.2 ball _ _ := rd (.comp .snd .fst) 3 x.ok.1
                  have known := ev_update (up₃ Kn) (up₃ I') (((X.two (ev_snd hd)).tag 1 (y := some x.a.2) (r' := maybe charged)
                    fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨rfl, p, p'⟩))
                  exact ex_keep known fun k hk => via_if
                    (((ev_snd hk).via (ev_num 0 13 (by decide)) ((fits_made F.n F.r.B hB).spec lib _ _)).test (forall_congr' fun j => by rw [load_eq]))
                    (fun _ => ex_respond (ev_left (up₃ (up K)) _) (ev_left (up₃ Pl) _) (ev_left (up₃ I') _) (ev_left X _)
                      (ev_put (ev_left (up₃ (up S)) _) (ev_left (up₃ (up K)) _) (set_known ((ev_snd hk).as fun _ z => ⟨z, fun j hj => by
                        by_cases q : j = i
                        · exact q ▸ r.ok.2.1
                        · rw [update_of_ne q] at hj; exact (hs.2.1 (κ, l)).2.2.2.2.2.2 j hj⟩) (ev_left (up₃ (up P)) _))) r.ok.2.1)
                    fun _ => Nilas.via_pure (deny (ev_left (up₃ (up S)) _))
        exact via_if (holds_of e e' (up K) Pl I' (ev_snd r.ok) (up S)) (fun _ => Nilas.ex_opt
          (fun o => (o.elim (charging s κ l a π.a i r.a ops) (respond s κ l π.a i)).via (lift V.G)) (ev_get Kn I') (fun _ => fresh) fun x _ =>
            ex_respond (ev_left (up K) _) (ev_left Pl _) (ev_left I' _) (rd (.comp .fst .snd) 3 x.ok.1) (ev_left (up S) _) r.ok.2.1)
          fun _ => Nilas.via_pure (deny (up S))) (fun _ _ => id) (by
            unfold lateFee; (conv_lhs => norm_num only [wd_eq, size_log, ↓reduceIte])
            simp only [Nat.reducePow, if_false] at t ⊢; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- From (the code of (κ, l, request), the rest) to the input of a step. -/
abbrev lay : Code := .pair (.pair nameAt fieldAt) .snd
variable (F) in
theorem lateCode : StepCode F fun x => ¬ early x := by
  let is (j : ℕ) : Code := ap .eq tagAt (.num j)
  refine ⟨.ite (is 7) (.comp (vouch_made F).code lay) (.ite (is 8) (.comp (request_made F).code lay) (.ite (is 9) (.comp (open_made F).code lay)
    (.comp (answer_made F).code lay))), fun {V} W y a u s w κ l x hx neat hW hu hs => ?_, Sized.out.trans (by decide +kernel)⟩
  have run_is (j k : ℕ) (t : Val) : run lib (is k) (input κ l j t u w) =
    pure (num (if num j = num k then 1 else 0), 7 + (k.size + 1) + 1 + (j.size + 1 + (k.size + 1)) + 1) := rfl
  have no {j k : ℕ} (t : Val) (e : j ≠ k) := (if_neg fun z => e (num.inj z) : (if num j = num k then 1 else 0) = 0) ▸ run_is j k t
  have yes (j : ℕ) (t : Val) := (if_pos rfl : (if num j = num j then 1 else 0) = 1) ▸ run_is j j t
  have fee : lateFee W y + 1000 ≤ actFee F W y x - 2 ^ 20 := by unfold lateFee actFee; rw [Nat.add_mul]; omega
  clear neat
  rw [← Common.via_self (act s κ l a x)]
  cases x
  case vouch ops terms =>
    have : (code terms).size ≤ W := le_trans (by change _ ≤ _ + ((code ops).size + (code terms).size + 1) + 1; omega) hW
    exact (ex_pos (yes 7 _) (by simp) (((vouch_made F).spec W y a u s w κ l ops terms this hu hs).after (k := 19) rfl)).mono (fun _ _ => id)
      (by norm_num [size_log] at *; omega)
  case request i msg sum =>
    have e : (code (.request i msg sum : Ask V.G)).size = Nat.size 8 + 1 + ((code i).size + ((code msg).size + (code sum).size + 1) + 1) + 1 := rfl
    exact (ex_zero (no (j := 8) _ (by decide)) (ex_pos (yes 8 _) (by simp) (((request_made F).spec W y a u s w κ l i msg sum (by omega) (by omega) hu hs).after
      (k := 19) rfl))).mono (fun _ _ => id) (by norm_num [size_log] at *; omega)
  case «open» i =>
    have e : (code (.open i : Ask V.G)).size = Nat.size 9 + 1 + (code i).size + 1 := rfl
    exact (ex_zero (no (j := 9) _ (by decide)) (ex_zero (no (j := 9) _ (by decide)) (ex_pos (yes 9 _) (by simp) (((open_made F).spec W y a u s w κ l i (by omega) hu hs).after
      (k := 19) rfl)))).mono (fun _ _ => id) (by norm_num [size_log] at *; omega)
  case answer i ops =>
    have e : (code (.answer i ops : Ask V.G)).size = Nat.size 10 + 1 + ((code i).size + (code ops).size + 1) + 1 := rfl
    exact (ex_zero (no (j := 10) _ (by decide)) (ex_zero (no (j := 10) _ (by decide)) (ex_zero (no (j := 10) _ (by decide)) (((answer_made F).spec W y a u s w κ l i ops (by omega) hu hs).after
      (k := 19) rfl)))).mono (fun _ _ => id) (by norm_num [size_log] at *; omega)
  all_goals exact absurd trivial hx
variable (F) in
theorem actCode (first : StepCode F early) (second : StepCode F fun x => ¬ early x) : ActCode F := by
  let steps : Code := .ite (ap .sub (.num 7) tagAt) first.code second.code
  refine ⟨.comp steps (.pair .fst (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .fst (.comp .snd (.comp .snd .snd)))
    (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))))))), fun {V} W y a u s w κ l x neat hW hu hs => ?_, by
      have : Sized first.code (2 ^ 16) := ⟨(Exists.choose_spec first).2⟩
      have : Sized second.code (2 ^ 16) := ⟨(Exists.choose_spec second).2⟩
      unfold steps; exact Sized.out.trans (by decide +kernel)⟩
  have big : 2 ^ 41 ≤ actFee F W y x := by unfold actFee; omega
  have hs' := full_of hs hu.2
  generalize e : pair w.fst (pair w.snd.fst (pair u.snd w.snd.snd.snd)) = w' at hs'
  have go : Ex lib 0 (stepPort V.G W y) (pair (code (κ, l, x)) (pair u.fst w')) (act s κ l a x) (left' V W) steps (actFee F W y x - 2 ^ 20 + 30) := by
    obtain ⟨j, t, c, j₁, j₂⟩ : ∃ j t, code x = pair (num j) t ∧ j < 16 ∧ (early x ↔ j < 7) := by
      cases x <;> exact ⟨_, _, rfl, by simp, by simp [early]⟩
    have s7 : Nat.size 7 = 3 := by decide
    have sj : j.size ≤ 4 := Nat.size_le.2 j₁
    have r : run lib (ap .sub (.num 7) tagAt) (pair (code (κ, l, x)) (pair u.fst w')) = pure (num (7 - j), Nat.size 7 + 1 + 7 + 1 + (Nat.size 7 + j.size + 1) + 1) := by
      change run lib _ (pair (pair _ (pair _ (code x))) _) = _; rw [c]; rfl
    by_cases k : early x
    · exact (ex_pos r (fun z => by have := num.inj z; have := j₂.1 k; omega) (first.spec W y a u.fst s w' κ l x k neat hW hu.1 hs')).mono (fun _ _ => id) (by rw [s7]; omega)
    · rw [show 7 - j = 0 by have := j₂.not.1 k; omega] at r
      exact (ex_zero r (second.spec W y a u.fst s w' κ l x k neat hW hu.1 hs')).mono (fun _ _ => id) (by rw [s7]; omega)
  exact (go.after (k := 37) (by rw [← e]; rfl)).mono (fun _ _ p => ⟨p.1, p.2.state⟩) (by omega)

/-! ## The host of the base game (`lean/RangeKeys/Statement/Game.lean`) -/
omit h
variable [h : Fine F]
theorem sim_step {β γ : Type} {T : β → γ → ℕ → Prop} {p : Step F.G β} {m : Cost.Run γ} (h : Sim 0 (stepPort F.G W y) T p m) :
    Sim 0 (needPort F W y) T (p.via fun x => call (R := RangeKeys.Below F.G) (Sum.inl x)) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih => cases x <;> exact Sim.ask (J := needPort F W y) (x := Sum.inl _) hc fun r w hr => ih r w hr
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem deny' {α : Type} [Data α] {s : State F.G} (h : Ev E v s (state W) c m) : Ev E v ((none : Option α), s) (after F W) (.pair (.num 0) c) (m + 2) :=
  (ev_both (⟨_, 1, rfl, ⟨rfl, le_trans (by decide) wide_large⟩, le_rfl⟩ : Ev E v (none : Option α) (sized (wide F)) (.num 0) 1) h).le (by omega)
variable (F) in
/-- On (the code of (party, string), the state). -/
theorem sign_made : Made 6700 fun c => ∀ W y a (s : State F.G) w (i : Party F.G) (m : Bytes), (code m).size ≤ W → state W s w →
    Ex lib 0 (needPort F W y) (pair (code (i, m)) w) (host a (.sign i m) s) (after F W) c (y.σ + 2 ^ 14 + 2 ^ 6 * W) := by
  apply Exists.intro
  refine ⟨fun W y a s w i m hm hs => ?_, ?_⟩
  · let v := pair (code (i, m)) w
    have sz : (code (i, m)).size ≤ W + 9 := by have := size_party i; change (code i).size + (code m).size + 1 ≤ _; omega
    have S : Ev lib v s (state W) _ _ := ev_snd hs
    have K : Ev lib v (i, m) (sized (W + 9)) _ _ := rd .fst 1 ⟨rfl, sz⟩
    have one := evMem (h := S.comp (c' := .comp .snd .snd) (r' := asSet) (e' := s.vouched) fun _ u => ⟨_, 3, rfl, u.2.2, le_rfl⟩) (h' := K)
    have two := (rd (E := lib) (v := v) (r := sized W) (x := m) (.comp .snd .fst) 3 ⟨rfl, hm⟩).comp (free_made F.pre h.out.2.2.2.2.2.2.2.2.2 |>.spec lib W m)
    have may := (ev_and (ev_not (ev_corrupt (rd (r := sized 8) (.comp .fst .fst) 3 ⟨rfl, size_party i⟩))) (ev_not (ev_and (ev_not one) (ev_not two)))).test
      (p' := s.MaySign i m) (and_congr_right fun _ => by rw [not_and_or, not_not, not_not])
    have ask := K.tag 8 (y := ()) (r' := fun _ w => w = asked (F := F) (.inr (i, m)) ∧ w.size ≤ W + 15) fun z e => by
      obtain ⟨rfl, -⟩ := e
      exact ⟨rfl, by change Nat.size 8 + 1 + (code (i, m)).size + 1 ≤ _; norm_num [size_log]; omega⟩
    have fee : (needPort F W y).fee (.inr (i, m)) = y.σ := rfl
    have yes := Ex.mapBy (f := (·, s)) (r' := after F W (β := Option Sig)) (ex_need (y := y) ask hm) fun o => ev_both (sized_of_code (rd .snd 1 o.ok.1)
      o.ok.2) (ev_left S _)
    rw [fee] at yes
    have all {d : Decidable (s.MaySign i m)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ may (fun _ => yes) fun _ => ex_pure (deny' (α := Sig) S)
    exact Ex.mono all (fun _ _ => id) (by norm_num [size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem hostOf (act : ActCode F) : HostCode F := by
  let asks : Code := .ite (ap .get (corrupt_made F.C).code (.comp .fst (.comp .snd .fst))) (.pair (.num 0) (.comp .snd .snd))
    (.comp act.code (.pair .fst (.pair (.pair (.comp .fst .snd) (.pair (corrupt_made F.C).code (.num 0))) (.comp .snd .snd))))
  refine ⟨.ite (tagIs 2) (.comp asks (.pair (.comp .snd .fst) .snd)) (.comp (sign_made F).code (.pair (.comp .snd .fst) (.comp .snd .snd))),
    fun W y a u s w x hx neat hW hu hs => ?_, by
      have : Sized (tagIs 2) 10 := ⟨by decide⟩
      have : Sized act.code (2 ^ 17 + 2 ^ 8) := ⟨(Exists.choose_spec act).2⟩
      unfold asks; exact Sized.out.trans (by decide +kernel)⟩
  have big : 2 ^ 41 + y.σ + 2 ^ 12 * W ≤ hostFee F W y := by unfold hostFee; omega
  cases x with
  | hash | commit => exact absurd rfl hx
  | sign i m =>
    have e : (code (.sign i m : Move F.G)).size = Nat.size 3 + 1 + ((code i).size + (code m).size + 1) + 1 := rfl
    exact (ex_zero (run_tag 3 2 _ _) (((sign_made F).spec W y a s w i m (by omega) hs).after (k := 7) rfl)).mono (fun _ _ => id) (by norm_num [size_log]; omega)
  | ask κ l x =>
    have e : (code (.ask κ l x : Move F.G)).size = Nat.size 2 + 1 + ((code κ).size + ((code l).size + (code x).size + 1) + 1) + 1 := rfl
    have less := actFee_le F W y x
    let v := pair (code (κ, l, x)) (pair u w)
    have go := Ex.from (((rd (E := lib) (v := v) (r := asCode) (x := (κ, l, x)) .fst 1 rfl).two (((rd (r := world) (x := a) (.comp .fst .snd) 3 hu).two
      (((corrupt_made F.C).spec lib v).two (rd (r := asCode) (x := (none : Option Bytes)) (.num 0) 1 rfl))).two (rd (r := fun _ z => z = w) (x := ()) (.comp .snd .snd) 3 rfl))))
      (p := (RangeKeys.act s κ l a x).via fun y => call (R := RangeKeys.Below F.G) (Sum.inl y)) fun _ ⟨_, _, e₁, p₁, _, _, e₂, ⟨u', _, e₃, p₂, t, _, e₄, p₃, p₄⟩, p₅⟩ => by
        subst e₁ e₂ e₃ e₄ p₁ p₄ p₅
        exact ⟨sim_step (act.spec (V := F.view) W y a (pair u' (pair t (num 0))) s _ κ l x neat (by omega) ⟨p₂, p₃, rfl, (by decide : (num 0).size ≤ 2 ^ 12)⟩ hs).out⟩
    have all {d : Decidable (l ∈ F.C)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ (ev_corrupt (E := lib) (v := v) (rd (r := sized 8) (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, size_party l⟩))
      (fun _ => ex_pure (deny' (α := x.Value) (rd (.comp .snd .snd) 3 hs))) fun _ => go
    exact (ex_pos (run_tag 2 2 _ _) (by simp) (all.after (k := 5) rfl)).mono (fun _ _ => id) (by norm_num [size_log]; omega)
variable (F) in
theorem hostCode (first : StepCode F early) (second : StepCode F fun x => ¬ early x) : HostCode F := hostOf F (actCode F first second)
end Cost.Range
