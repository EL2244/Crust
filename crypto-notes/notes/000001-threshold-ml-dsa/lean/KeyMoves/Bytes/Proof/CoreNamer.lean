import KeyMoves.Bytes.Proof.CoreNamerBase

/-! # The namer has the law of the oracles -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {F : Frame T} {G : Scene F} {α : Type} {u : Store F} {t : Read' F}

/-- The table on bytes that the namer holds. -/
def Store.tbl (u : Store F) : Tbl F | .inl z => u.vals z | .inr (.inl o) => u.strs o | .inr (.inr c) => u.coins c
def Store.abs (u : Store F) : List (Place × ℕ) × Tbl F × Read F := (u.signed, u.tbl, u.links)
theorem tbl_val {u' : Store F} {z a} (h : u'.vals = update u.vals z (some a)) (h₁ : u'.strs = u.strs) (h₂ : u'.coins = u.coins) :
    u'.tbl = put u.tbl (.inl z) a := eq_put (by simp [Store.tbl, h]) (by rintro (y | y | y) e <;> simp_all [Store.tbl])
theorem tbl_str {u' : Store F} {o a} (h : u'.strs = update u.strs o (some a)) (h₁ : u'.vals = u.vals) (h₂ : u'.coins = u.coins) :
    u'.tbl = put u.tbl (.inr (.inl o)) a := eq_put (by simp [Store.tbl, h]) (by rintro (y | y | y) e <;> simp_all [Store.tbl])
theorem tbl_coins {u' : Store F} {c a} (h : u'.coins = update u.coins c (some a)) (h₁ : u'.vals = u.vals) (h₂ : u'.strs = u.strs) :
    u'.tbl = put u.tbl (.inr (.inr c)) a := eq_put (by simp [Store.tbl, h]) (by rintro (y | y | y) e <;> simp_all [Store.tbl, Prod.ext_iff])
theorem Tidy.same {u' : Store F} (h : Tidy u t) (a : u'.book.got = u.book.got := by rfl) (b : u'.named = u.named := by rfl) (c : u'.seen = u.seen := by rfl)
    (d : u'.signed = u.signed := by rfl) : Tidy u' t :=
  ⟨by simpa only [Book.Has, a, d] using h.terms, c ▸ h.seen, by simpa only [Book.Has, a, b] using h.spare, by simpa only [Book.Has, a] using h.sig⟩

variable (G) in
/-- The answer has the law of the oracles, and the store stays tidy. -/
def Mirrors (c : Call F) (u : Store F) (p : PMF ((c.Ans × Store F) × Read' F)) : Prop :=
  p.map (fun r => (r.1.1, r.1.2.abs)) = lazyHost G c u.abs ∧ ∀ r ∈ p.support, Tidy r.1.2 r.2
theorem Mirrors.pure {c : Call F} {a u'} (e : lazyHost G c u.abs = .pure (a, u'.abs)) (h : Tidy u' t) : Mirrors G c u (.pure ((a, u'), t)) :=
  ⟨(PMF.pure_map ..).trans e.symm, fun r hr => by rw [PMF.mem_support_pure_iff] at hr; exact hr ▸ h⟩
theorem Mirrors.map {c : Call F} {γ : Type} {l : PMF γ} {f : γ → (c.Ans × Store F) × Read' F} (e : lazyHost G c u.abs = l.map fun x => ((f x).1.1, (f x).1.2.abs))
    (h : ∀ x, Tidy (f x).1.2 (f x).2) : Mirrors G c u (l.map f) :=
  ⟨(PMF.map_comp ..).trans e.symm, fun r hr => by obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h x⟩
theorem fresh_val (h : Tidy u t) {z σ} (e : u.vals z = none) (a : σ.isSig = false) (b : σ.isSpare = false ∨ σ = .spare u.named.length) : Mirrors G (.val z) u
    (lawWith (ro G.laws) ((fun r => (r.1.val, { r.2 with vals := update u.vals z (some r.1.val) })) <$> u.fresh σ) t) := by
  obtain ⟨law, tidy⟩ := fresh_law (G := G) h a b
  rw [lawWith_map, law, PMF.map_comp]
  refine .map ?_ fun r => (tidy r).same
  rw [lazyHost, ro_put _ (show u.abs.2.1 (.inl z) = none from e), show Table.law F (.inl z) = _ from (blank_val G).symm, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext rfl (Prod.ext (tbl_val (u := u) (by rfl) (by rfl) (by rfl)).symm rfl)))

theorem answer_mirrors (h : Tidy u t) (c : Call F) : Mirrors G c u (lawWith (ro G.laws) (Store.answer G c u) t) := by
  cases c
  case str o =>
    rw [Store.answer]; split <;> rename_i e
    · exact .pure (by rw [lazyHost, ro_some _ (show u.abs.2.1 (.inr (.inl o)) = _ from e), PMF.pure_map]) h
    obtain ⟨law, tidy⟩ := fresh_law (G := G) h (store_term (G := G) o).1 (.inl (store_term o).2)
    rw [lawWith_map, law, PMF.map_comp]
    refine .map ?_ fun r => (tidy r).same
    rw [lazyHost, ro_put _ (show u.abs.2.1 (.inr (.inl o)) = none from e), show Table.law F (.inr (.inl o)) = _ from (blank_flip G (u.term G o).2).symm,
      PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext rfl (Prod.ext (tbl_str (u := u) (by rfl) (by rfl) (by rfl)).symm rfl)))
  case val z =>
    rw [Store.answer]; split <;> rename_i e
    · exact .pure (by rw [lazyHost, ro_some _ (show u.abs.2.1 (.inl z) = _ from e), PMF.pure_map]) h
    split <;> rename_i y e'
    · split
      · exact fresh_val h e rfl (.inr rfl)
      have : t (.inl y) = none := by_contra fun n => ‹_ ∉ _› (h.seen y n)
      rw [lawWith_map, readPos, lawWith_call, ro_put _ this, PMF.map_comp]
      refine .map ?_ fun a => ⟨fun σ n => h.terms σ ((put_ne_none n).resolve_left Sum.inr_ne_inl), fun y' n => ?_, h.spare, h.sig⟩
      · rw [lazyHost, ro_put _ (show u.abs.2.1 (.inl z) = none from e), PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext rfl (Prod.ext (tbl_val (u := u) (by rfl) (by rfl) (by rfl)).symm rfl)))
      · exact List.mem_cons.2 ((put_ne_none n).imp Sum.inl.inj (h.seen y'))
    · exact fresh_val h e (spot_term e').1 (.inl (spot_term e').2)
  case coins p K j n =>
    rw [Store.answer]; split <;> rename_i e
    · exact .pure (by rw [lazyHost, ro_some _ (show u.abs.2.1 (.inr (.inr (p, K, j, n))) = _ from e), PMF.pure_map]) h
    obtain ⟨law, tidy⟩ := fresh_law (G := G) (σ := .cap (.kept p (G.com K) j n)) h rfl (.inl rfl)
    rw [lawWith_map, law, PMF.map_comp]
    refine .map ?_ fun r => (tidy r).same
    rw [lazyHost, ro_put _ (show u.abs.2.1 (.inr (.inr (p, K, j, n))) = none from e),
      show Table.law F (.inr (.inr (p, K, j, n))) = _ from (blank_coins G).symm, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext rfl (Prod.ext (tbl_coins (u := u) (by rfl) (by rfl) (by rfl)).symm rfl)))
  case kem a =>
    cases a
    case «open» p c =>
      rw [show Store.answer G (.kem (.open p c)) u = pure (openRead G.keys u.links p c, u) by rw [Store.answer]; unfold openRead; congr!]
      exact .pure (by rw [lazyHost]; rfl) h
    rename_i x
    rw [Store.answer]; split <;> rename_i e
    · exact .pure (by rw [lazyHost, show u.abs.2.2 x = _ from e]) h
    obtain ⟨law, tidy⟩ := fresh_law (G := G) (σ := .cap (u.mode.toward x)) h rfl (.inl rfl)
    have two (r) := fresh_law (G := G) (σ := .sec (u.mode.toward x)) (tidy r) rfl (.inl rfl)
    simp only [lawWith_seq, law, PMF.bind_map, Function.comp_def, (two _).1, lawWith_pure]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [lazyHost, show u.abs.2.2 x = none from e, unif_prod, ← blank_coins G, ← blank_secret G]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.pure_map, Function.comp_def]
      rfl
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨a, -, b, -, rfl⟩ := hr
      exact ((two a).2 b).same
  case opens => exact .pure rfl h
  case check => exact .pure rfl h
  case sign p d =>
    have : t (.inr (.sig u.signed.length p d)) = none := by_contra fun n => (h.terms _ n).elim (fun e => nomatch h.sig _ e)
      fun ⟨_, _, _, e, l⟩ => by cases e; exact l.false
    rw [Store.answer, lawWith_map, readTerm, lawWith_call, ro_put _ this, PMF.map_comp]
    refine .map ?_ fun a => ⟨fun σ n => ?_, fun y n => h.seen y ((put_ne_none n).resolve_left Sum.inl_ne_inr), h.spare, h.sig⟩
    · rw [lazyHost, ← law_sig G u.signed.length, PMF.map_comp]; rfl
    · exact (put_ne_none n).elim (fun e => .inr ⟨_, _, _, Sum.inr.inj e, Nat.lt_succ_self _⟩)
        fun e => (h.terms σ e).imp_right fun ⟨n, p, d, e, l⟩ => ⟨n, p, d, e, l.trans (Nat.lt_succ_self _)⟩

variable (G) (C : Picks (On T)) (i : Bool)
theorem namer_law (p : Prog (Told F) Told.Ans α) (φ : α → ℝ≥0∞) :
    mean (lazy G.laws (p.serve (namer G) {}) fun _ => none) (fun r => φ r.1) = lazily G (p.via untell) φ := by
  have := lawWith_abs_inv (h := under (ro G.laws) (namer G)) (h' := fun c s => lawWith (lazyHost G) (untell c) s) (fun z => z.1.abs)
    (Inv := fun z => Tidy z.1 z.2) (fun c z h => ?_) p (s := ({}, fun _ => none)) ⟨fun _ e => (e rfl).elim, fun _ e => (e rfl).elim, nofun, nofun⟩
  · rw [lazy_eq_lawWith, mean_map]
    refine (mean_lawWith_serve (ro G.laws) (namer G) p {} _ _).trans ?_
    rw [lazily, lawWith_via, show (([], fun _ => none, fun _ => none) : _ × Tbl F × Read F) = Store.abs {} from
      Prod.ext rfl (Prod.ext (funext (by rintro (_ | _ | _) <;> rfl)) rfl), ← this, mean_map]
  cases c with
  | inl c =>
    obtain ⟨a, b⟩ := answer_mirrors (G := G) h c
    refine ⟨(PMF.map_comp ..).trans (a.trans (lawWith_call ..).symm), fun r hr => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact b x hx
  | inr f =>
    simp only [under, namer, untell, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff]
    exact ⟨rfl, fun _ e => e ▸ h.same⟩
theorem lift_untell (p : Prog (Call F) Call.Ans α) : (lift p).via untell = p := by
  rw [lift, via_via]; simp only [via_call, untell, via_self]
theorem told_untell {σ : Type} (view : σ → State (On T)) (f m z) : (told G view f m z).via untell = longer G.P view f m z := by
  cases m
  case act =>
    simp only [told, longer]; split
    · simp only [via_bind, lift_untell, tell, via_call, untell, pure_bind, via_pure, bind_pure]
    · exact lift_untell _
  all_goals exact lift_untell _
theorem byteRun_law (A : Prog (@Move T) (fun _ => @Answer T) α) (φ : α × Held T → ℝ≥0∞) :
    mean (lazy G.laws (byteRun G C i A) fun _ => none) (fun r => φ (r.1, r.2.1)) = lazily G (A.serve (longer G.P (·.1) (midB C i G.P)) (first T)) φ := by
  rw [show longer G.P (·.1) (midB C i G.P) = fun m z => (toldB G C i m z).via untell from funext fun m => funext fun z => (told_untell ..).symm, ← via_serve,
    ← namer_law, serve_serve_pair, lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]
  exact (mean_lawWith_map (ro G.laws) (fun a : ((α × Held T) × Store F) × Read' F => φ a.1.1)
    (fun r : α × Held T × Store F => ((r.1, r.2.1), r.2.2)) (byteRun G C i A) fun _ => none).symm

end KeyMoves.Bytes
