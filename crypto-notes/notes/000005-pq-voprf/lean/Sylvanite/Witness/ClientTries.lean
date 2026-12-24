import Sylvanite.Witness.ClientNumbers
/-! A server that tries again after each rejection. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak K : Type} {M : Model Q R}

namespace Scheme
variable (S : Scheme Q R Leak) (t : Bytes) (xs : List Bytes) (reply : K → Bytes → Comp Q R Bytes)

/-- Up to `n` sessions, numbered from `j`, until one accepts. -/
def retries (k : K) : (n j : ℕ) → Env M Leak Unit
  | 0, _ => pure ()
  | n + 1, j => do
    let (_, some req) ← call (RG := Cli.Ans Leak) (.start 0 t xs) | pure ()
    let r ← alone (hon (reply k req))
    let (_, none) ← call (RG := Cli.Ans Leak) (.finish j r) | pure ()
    retries k n (j + 1)

/-- Makes a key and tries `n` times. -/
def persist (mk : Comp Q R (Option (K × Bytes))) (n : ℕ) : Env M Leak Unit := do
  let some (k, pk) ← alone (hon mk) | pure ()
  let _ ← call (RG := Cli.Ans Leak) (.load (.full pk none))
  retries t xs reply k n 0

/-- Returns `false` if a client accepts a wrong output. -/
def retryExp (k : K) (pk : Bytes) (ck : S.CK) : ℕ → Comp Q R Bool
  | 0 => pure true
  | n + 1 => do
    let (_, some (req, st)) ← S.blind ck t xs | pure true
    let r ← reply k req
    let ((_, some out), _) ← S.finalize st r | retryExp k pk ck n
    (· && true) <$> agrees S [(S.cref ck, pk)] ⟨S.cref ck, t, xs, out⟩

def persistExp (mk : Comp Q R (Option (K × Bytes))) (n : ℕ) : Comp Q R Bool := do
  let some (k, pk, ck) ← S.loaded mk | pure true
  S.retryExp t xs reply k pk ck n

theorem serve_retries {lim : ℕ∞} (k : K) (pk ck n) (ss sh pin) (rej : ℕ) (hl : (rej + n : ℕ) ≤ lim) :
    (serve (S.clients lim) (retries (M := M) t xs reply k n ss.length)
        ⟨[some ck], ss, [(S.cref ck, pk)], sh, pin, [], rej⟩ >>= fun o =>
      hon (every (o.2.accepted.map (S.agrees o.2.valid)))) = hon (S.retryExp t xs reply k pk ck n) := by
  induction n generalizing ss rej with
  | zero => rfl
  | succ n ih =>
    have h0 : ¬ lim ≤ rej := fun h => absurd (hl.trans h) (by norm_cast; omega)
    simp only [retries, retryExp, serve_bind, serve_call, clients, List.getElem?_cons_zero, hon_bind,
      bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
    congr 1; funext o
    rcases o with ⟨l', _ | ⟨req, st⟩⟩
    · rfl
    simp only [Option.map_some, serve_bind, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind]
    congr 1; funext r
    simp only [clients, List.getElem?_concat_length, h0, if_false, hon_bind, bind_assoc, hon_pure,
      pure_bind, pure_def, pure_bind', serve_pure]
    congr 1; funext o
    rcases o with ⟨⟨l'', _ | out⟩, st'⟩
    · have := ih ((ss ++ [some ((S.cref ck, t, xs), st)]).set ss.length (some ((S.cref ck, t, xs), st')))
        (rej + 1) (by rwa [add_assoc, add_comm 1])
      simpa using this
    · simp [every]

theorem verifAdv_persist {lim : ℕ∞} {n : ℕ} (hl : n ≤ lim) (mk : Comp Q R (Option (K × Bytes))) :
    S.verifAdv lim (persist (M := M) t xs reply mk n) =
      M.run (hon (S.persistExp t xs reply mk n)) false := by
  rw [verifAdv]; congr 2
  simp only [persist, persistExp, loaded, serve_bind, serve_alone, hon_bind, bind_map_left, bind_assoc]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [serve_bind, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure,
    pure_bind, pure_def, pure_bind']
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · cases n <;> rfl
  exact S.serve_retries t xs reply k pk ck n [] _ _ 0 (by simpa using hl)

variable {S t xs} {H : ∀ q, R q} {Γ : Type} [Fintype Γ] [Nonempty Γ] {rep : K → Bytes → Γ → Comp Q R Bytes}

/-- One of `|Γ|` guesses wins at once, and the others leave the chance `p`. -/
theorem guess_step {f : Γ → PMF Bool} {p q : ℝ≥0∞} (hq : q ≤ 1) (g : Γ) (h1 : 1 ≤ f g false)
    (h : ∀ g, p * q ≤ f g false) :
    ((Fintype.card Γ : ℝ≥0∞)⁻¹ + (1 - (Fintype.card Γ : ℝ≥0∞)⁻¹) * p) * q ≤
      (PMF.uniformOfFintype Γ).bind f false := by
  classical
  set c := (Fintype.card Γ : ℝ≥0∞)⁻¹
  have e : 1 - c = ∑ _a ∈ Finset.univ.erase g, c := by
    refine (ENNReal.eq_sub_of_add_eq (by simp [c]) ?_).symm
    rw [Finset.sum_erase_add _ (fun _ => c) (Finset.mem_univ g)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ g), add_mul, e,
    Finset.sum_mul, Finset.sum_mul]
  simp only [PMF.uniformOfFintype_apply]
  exact add_le_add (mul_le_mul_right (hq.trans h1) _)
    (Finset.sum_le_sum fun a _ => by rw [mul_assoc]; exact mul_le_mul_right (h a) _)

theorem hit_succ {c : ℝ≥0∞} (hc : c ≤ 1) (n : ℕ) :
    1 - (1 - c) ^ (n + 1) = c + (1 - c) * (1 - (1 - c) ^ n) := by
  have h : (1 - c) ^ n ≤ 1 := pow_le_one' tsub_le_self n
  refine (ENNReal.eq_sub_of_add_eq (by finiteness) ?_).symm
  rw [pow_succ', add_assoc, ← mul_add, tsub_add_cancel_of_le h, mul_one, add_tsub_cancel_of_le hc]

theorem retryExp_ge {k pk ck}
    (h : ∀ l req st, (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support →
      (∀ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        ∀ out ∈ o.1.2, (agrees S [(S.cref ck, pk)] ⟨S.cref ck, t, xs, out⟩).eval H = PMF.pure false) ∧
      ∃ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        o.1.2.isSome) (n : ℕ) :
    (1 - (1 - (Fintype.card Γ : ℝ≥0∞)⁻¹) ^ n) *
        (every ((List.replicate n xs).map fun x => (·.2.isSome) <$> S.blind ck t x)).eval H true
      ≤ (S.retryExp t xs (guessing rep) k pk ck n).eval H false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hit_succ (by simp [Nat.one_le_iff_ne_zero])]
    simp only [List.replicate_succ, List.map_cons, every, retryExp, eval_bind, eval_map, PMF.bind_map,
      Function.comp_def]
    refine bind_le ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩ hb
    · simp
    obtain ⟨hw, g, hg⟩ := h _ _ _ hb
    simp only [pure_def, eval_pure, Option.isSome_some, Bool.true_and, PMF.bind_pure, guessing, eval_bind,
      eval_coin, PMF.bind_bind]
    refine guess_step (PMF.coe_le_one ..) g (le_bind_of fun r hr => ?_) fun g => ?_
    · refine (bind_congr_support _ ?_).trans (PMF.bind_const ..)
      rintro ⟨⟨l', _ | out⟩, s'⟩ ho
      · cases hg r hr _ ho
      · simp [hw g r hr _ ho out rfl, PMF.pure_map]
    · have one : ∀ {α} {p : PMF α} {f : α → PMF Bool} {c}, (∀ a ∈ p.support, c ≤ f a false) →
          c ≤ p.bind f false := fun {α p f c} h => by
        simpa using bind_le (p := p) (f := fun _ => PMF.pure true) (x := true) (c := c)
          fun a ha => by simpa using h a ha
      refine one fun r hr => one ?_
      rintro ⟨⟨l', _ | out⟩, s'⟩ ho
      · exact ih
      · simp only [eval_map, hw g r hr _ ho out rfl, PMF.pure_map, Bool.false_and, PMF.pure_apply, if_true]
        exact mul_le_one' tsub_le_self (PMF.coe_le_one ..)

theorem persistExp_ge {mk : Comp Q R (Option (K × Bytes))} {ok : K → Comp Q R Bool}
    (h : ∀ k pk ck l req st, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support → true ∈ ((ok k).eval H).support →
      (∀ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        ∀ out ∈ o.1.2, (agrees S [(S.cref ck, pk)] ⟨S.cref ck, t, xs, out⟩).eval H = PMF.pure false) ∧
      ∃ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        o.1.2.isSome) (n : ℕ) :
    (1 - (1 - (Fintype.card Γ : ℝ≥0∞)⁻¹) ^ n) * (S.completes mk t (List.replicate n xs) ok).eval H true
      ≤ (S.persistExp t xs (guessing rep) mk n).eval H false := by
  simp only [completes, persistExp, eval_bind]
  refine bind_le ?_
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [eval_bind]
  by_cases ho : true ∈ ((ok k).eval H).support
  · refine le_trans (mul_le_mul_right ?_ _) (retryExp_ge (fun _ _ _ hb => h _ _ _ _ _ _ hk hb ho) n)
    simpa using bind_le (c := 1) (g := PMF.pure) (y := true) (x := true)
      (f := fun b => (if b = true then ok k else pure false).eval H) fun b _ => by
        cases b
        · simp
        · simpa using PMF.coe_le_one ..
  · have : true ∉ (((every ((List.replicate n xs).map fun x => (·.2.isSome) <$> S.blind ck t x)).eval H).bind
        fun b => (if b = true then ok k else pure false).eval H).support := by
      simp only [PMF.mem_support_bind_iff, not_exists, not_and]
      rintro (_ | _) -
      · simp
      · simpa using ho
    rw [(PMF.apply_eq_zero_iff ..).2 this]; simp

end Scheme

variable {t : Bytes} {xs : List Bytes} {reply : K → Bytes → Comp Q R Bytes}

theorem hashes_persist {mk : Comp Q R (Option (K × Bytes))} {a b : ℕ} (hm : mk.QBound a)
    (hr : ∀ k r, (reply k r).QBound b) (n) :
    Model.Hashes (Scheme.persist (M := M) (Leak := Leak) t xs reply mk n) (a + n * b) := by
  have : ∀ k n j, Model.Hashes (Scheme.retries (M := M) (Leak := Leak) t xs reply k n j) (n * b) := by
    intro k n
    induction n with
    | zero => exact fun _ => .pure _ _
    | succ n ih =>
      refine fun j => .bind0 (hashes_call _) fun _ => ?_
      split
      swap; · exact .pure _ _
      refine .bind' (m := n * b) (hashes_alone (hr ..)) (fun _ => .bind0 (hashes_call _) fun _ => ?_)
        (by rw [add_mul]; omega)
      split
      exacts [ih _, .pure _ _]
  refine .bind (hashes_alone hm) fun o => ?_
  split
  exacts [.bind0 (hashes_call _) fun _ => this .., .pure _ _]

theorem calls_persist (mk : Comp Q R (Option (K × Bytes))) {w : Cli (List Bytes) → ℕ} {a b : ℕ}
    (hl : ∀ l, w (.load l) = a) (hs : ∀ j r, w (.start 0 t xs) + w (.finish j r) = b) (n) :
    Calls (Scheme.persist (M := M) (Leak := Leak) t xs reply mk n) w (a + n * b) := by
  have : ∀ k n j, Calls (Scheme.retries (M := M) (Leak := Leak) t xs reply k n j) w (n * b) := by
    intro k n
    induction n with
    | zero => exact fun _ => .pure _ _ _
    | succ n ih =>
      have := hs 0 []
      refine fun j => .bind' (m := b - w (.start 0 t xs) + n * b) (Calls.call _ _) (fun _ => ?_)
        (by rw [add_mul]; omega)
      split
      swap; · exact .pure _ _
      refine .bind0 (Calls.alone _ _) fun r => .bind' (m := n * b) (Calls.call _ _) (fun _ => ?_)
        (by have := hs j r; omega)
      split
      exacts [ih _, .pure _ _]
  refine .bind0 (Calls.alone _ _) fun o => ?_
  split
  exacts [.bind' (Calls.call _ _) (fun _ => this ..) (by rw [hl]), .pure _ _]

end Sylvanite.Final

namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge
open _root_.Sylvanite.Comp hiding pure

section
variable {S : Suite} {Z : Seeding S} {W : S.Codec} {Q : Type} {R : Q → Type} {Leak : Type}
  {T : ∀ q, Z.R q} {C : Scheme Q R Leak} {H : ∀ q, R q} {eo : S.H.Out → Final.Bytes} {D fin}
  {g : ∀ q, Comp Q R (Z.R q)} (hg : ∀ q, (g q).eval H = PMF.pure (T q))
  (hZ : Z.Supported) (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
  (hreq : Function.Injective W.req) (heo : Function.Injective eo)
  {tag : S.H.Tag} {δ : Fin S.P.nMain → S.P.F} {i : Fin S.P.nMain}
  {Γ : Type} [Fintype Γ] [Nonempty Γ] {pat : Γ → Fin S.P.nGrp → S.P.F}
  {gen : Z.M (Option S.ServerKey)} (hgen : ∀ sk, some sk ∈ (gen.eval T).support → Made T id sk)
include hg hZ hN hB hreq heo hgen

/-- `n` tries win with probability at least `1 - (1 - 1 / |Γ|) ^ n` times that of `n` complete sessions in which `distinct`
holds: each guess fits with probability at least `1 / |Γ|`, and an accepted reply is never right. -/
theorem tries_won (L : Runs Z W C H T eo S.checkKey D fin) {fits} (ha : Accepts fin δ fits)
    (hu : Unblinds fin) (hpat : ∀ t, ∃ g, fits (Z.sel t) (pat g))
    (hfn : ∀ sk ref x, Made T id sk →
      (S.checkKey sk.pk sk.π).val (induced T) = some (some ⟨sk.kid, sk.full⟩) →
      (∃ l ck, (l, some ck) ∈ ((C.validate (W.pk (sk.pk, sk.π)) none).eval H).support) →
      ∃ o, (S.direct sk tag x).val (induced T) = some o ∧
      (C.fn (W.pk (sk.pk, sk.π)) ref (W.tag tag) (W.input x)).eval H = PMF.pure (o.map eo))
    (xs : S.Inputs) (n : ℕ) :
    let mk := (publish Z W gen).subst g
    (1 - (1 - (Fintype.card Γ : ℝ≥0∞)⁻¹) ^ n) *
        (C.completes mk (W.tag tag) (List.replicate n (W.inputs xs))
          fun sk => (Z.lift (distinct tag xs δ i sk)).subst g).eval H true
      ≤ (C.persistExp (W.tag tag) (W.inputs xs)
        (guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g) mk n).eval H false := by
  intro mk
  refine persistExp_ge (fun sk pk ck l req s hk hb ho => ?_) n
  obtain ⟨m, rfl, r, h, x, t, γ, rfl, hh, hx, hγ, hd, hs⟩ := session_facts hg hZ hN hB hgen L hk hb
  have hv := (mem_loaded hk).2.imp fun l h => Exists.intro (p := fun ck =>
    (l, some ck) ∈ ((C.validate (W.pk (sk.pk, sk.π)) none).eval H).support) ck h
  rw [eval_subst_of _ _ _ hg, eval_lift] at ho
  obtain ⟨hz, hne⟩ := of_distinct ho hh hx
  refine ⟨fun b resp hr res hres out hout => ?_, ?_⟩
  · obtain ⟨hc, e⟩ := val_shifted (induced T) sk.kid tag r.ct (decrypt sk.coins.S r.ct) δ (pat b)
    obtain rfl := mem_cheat hg hreq e hr
    obtain ⟨o, e1, e2⟩ := hu _ _ (induced T)
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 ((L.finalize _ _ _ _ hs e1 _ hres).symm.trans hout)
    rw [e2 y rfl, hd, unblind_shifted hz hγ]
    simp only [agrees, List.lookup_cons_self, Codec.inputs, List.length_ofFn, ne_eq, not_true, if_false]
    refine every_false ?_ ⟨_, List.mem_map_of_mem (a := (W.input (xs i), _)) (List.mem_iff_getElem.2
      ⟨i, by simp, by simp; rfl⟩), ?_⟩
    · simp only [List.forall_mem_map]
      rintro ⟨a, y⟩ hm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.of_mem_zip hm).1
      obtain ⟨o, -, e⟩ := hfn sk (C.cref ck) (xs j) m.1 m.2 hv
      exact ⟨_, by rw [eval_map, e, PMF.pure_map]⟩
    · obtain ⟨o, e', e⟩ := hfn sk (C.cref ck) (xs i) m.1 m.2 hv
      rw [val_direct hh (hx i).1 (hz i)] at e'
      obtain rfl := Option.some.inj e'
      rw [eval_map, e, PMF.pure_map]
      simp [heo.eq_iff, hne.symm]
  · obtain ⟨b, hb⟩ := hpat t
    obtain ⟨o, e1, e2⟩ := ha sk.kid tag xs r.ct (Z.sel t) _ _ x γ hb hz hγ (induced T)
    refine ⟨b, fun resp hr res hres => ?_⟩
    obtain rfl := mem_cheat hg hreq (by rw [hd]; exact e1) hr
    rw [L.finalize _ _ _ _ hs e2 _ hres]; rfl
end

end Sylvanite.Witness
