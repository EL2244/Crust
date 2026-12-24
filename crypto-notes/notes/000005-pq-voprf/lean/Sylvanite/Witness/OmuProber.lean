import Sylvanite.Spec.Final.Server
import Sylvanite.Witness.PrfTools
/-!
A forger for the one-more game that sends fixed requests and computes outputs from the public key
and the replies. It wins when the replies give the key away.
-/
open ENNReal
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.Prober
open Final Final.Model Final.Scheme Privacy
open Sylvanite.Comp hiding pure

section wrap
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' τ α β : Type} {RG : G → Type}
  {RG' : G' → Type} (g : ∀ q, τ → M.Adv G' RG' (RG q × τ))
@[simp] theorem wrap_pure (a : α) (t) : wrap g (.pure a) t = .pure (a, t) := rfl
@[simp] theorem wrap_bind (A : M.Adv G RG α) (k : α → M.Adv G RG β) (t) :
    wrap g (A >>= k) t = wrap g A t >>= fun o => wrap g (k o.1) o.2 := sim_bind ..
@[simp] theorem wrap_map (f : α → β) (A : M.Adv G RG α) (t) :
    wrap g (f <$> A) t = (fun o => (f o.1, o.2)) <$> wrap g A t := sim_map ..
@[simp] theorem wrap_call (q : G) (t) : wrap g (call q) t = g q t := sim_ask ..
@[simp] theorem wrap_alone (c : M.Prog α) (t) : wrap g (alone c) t = (·, t) <$> alone c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
theorem hon_bind (c : Comp Q R α) (k : α → Comp Q R β) :
    hon (M := M) (c >>= k) = hon c >>= fun a => hon (k a) := subst_bind ..
theorem hon_map (f : α → β) (c : Comp Q R α) : hon (M := M) (f <$> c) = f <$> hon c := subst_map ..
theorem hon_pure (a : α) : hon (M := M) (.pure a) = .pure a := rfl
end wrap

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (M : Model Q R) (t : Bytes)

/-- Runs `f` on each element, in order. -/
def each {Q R α β} (f : α → Comp Q R β) : List α → Comp Q R (List β)
  | [] => pure []
  | x :: xs => do let y ← f x; (y :: ·) <$> each f xs

/-- The book after the requests `rs` were all answered. -/
def after (rs : List Bytes) (b : Book) : Book := rs.foldl (fun b r => b.answer (0, t, S.reqId r)) b

/-- The number of pairs that a forgery needs after these requests. -/
def need (rs : List Bytes) : ℕ := (after S t rs { keys := 1 }).cnt 0 t * S.nOut + 1

/-- Sends the requests `rs` under tag `t`, then computes outputs with `F` from the public key,
its reference and the replies. -/
def prober (rs : List Bytes) (F : Bytes → Bytes → List (Option Bytes) → Bytes → Comp Q R Bytes)
    (xs : List Bytes) : M.Adv Srv (Srv.Ans Leak) Forgery := do
  let some (pk, ref) := (← call (RG := Srv.Ans Leak) (.key none)).2 | pure (0, t, [])
  let as ← each (fun r => Prod.snd <$> call (RG := Srv.Ans Leak) (.eval 0 t r)) rs
  let ps ← alone (hon (each (fun x => (x, ·) <$> F pk ref as x) (xs.take (need S t rs))))
  pure (0, t, ps)

noncomputable def fresh : Comp Q R (Option (S.SK × Bytes)) := do
  Prod.snd <$> S.keyGen (← Comp.coin S.seed)

def defined (xs : List Bytes) : Option (S.SK × Bytes) → Comp Q R Bool
  | none => pure false
  | some k => every (xs.map fun x => (·.2.isSome) <$> S.evaluate k.1 t x)

/-- KeyGen succeeds and Evaluate is defined on the inputs `xs`. -/
noncomputable def usable (xs : List Bytes) : Comp Q R Bool := fresh S >>= defined S t xs

/-- The book after the requests `rs` had the replies `as`. -/
def booked : List Bytes → List (Option Bytes) → Book → Book
  | r :: rs, a :: as, b => booked rs as (if a.isSome then b.answer (0, t, S.reqId r) else b)
  | _, _, b => b

variable {S M t}

theorem booked_eq {rs as} (hl : as.length = rs.length) (h : ∀ a ∈ as, a.isSome) (b) :
    booked S t rs as b = after S t rs b := by
  induction rs generalizing as b with
  | nil => cases as <;> rfl
  | cons r rs ih =>
    rcases as with _ | ⟨a, as⟩; · cases hl
    rw [booked, if_pos (h a (by simp)), ih (by simpa using hl) fun a ha => h a (by simp [ha])]; rfl

theorem after_facts (rs b) : (after S t rs b).corrupt = b.corrupt ∧ (after S t rs b).given = b.given ∧
    (after S t rs b).cnt 0 t ≤ b.cnt 0 t + rs.length := by
  induction rs generalizing b with
  | nil => exact ⟨rfl, rfl, le_rfl⟩
  | cons r rs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (b.answer (0, t, S.reqId r))
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> unfold Book.answer <;> split_ifs <;> simp
    omega

theorem serve_asks {s : S.Servers} {sk pk} (hs : s.keys[0]? = some (some (sk, pk))) (rs b) :
    serve (M := M) S.servers (wrap S.noted
      (each (fun r => Prod.snd <$> call (RG := Srv.Ans Leak) (.eval 0 t r)) rs) b) s =
      (fun as => ((as, booked S t rs as b), s)) <$>
        hon (each (fun r => Prod.snd <$> S.blindEval sk t r) rs) := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    simp only [each, wrap_bind, wrap_map, wrap_call, noted, serve_bind, serve_map, serve_call,
      servers, onKey, hs, hon_bind, hon_map, map_bind, bind_map_left, Functor.map_map, ih, note]
    rfl

theorem serve_every {s : S.Servers} {sk pk} (hs : s.keys[0]? = some (some (sk, pk)))
    (ps : List (Bytes × Bytes)) :
    serve (M := M) S.servers (every (ps.map fun io =>
      Prod.snd <$> call (RG := Srv.Ans Leak) (.check 0 t io.1 io.2))) s =
      (·, s) <$> hon (every (ps.map fun io => Prod.snd <$> S.verify sk t io.1 io.2)) := by
  induction ps with
  | nil => rfl
  | cons io ps ih =>
    simp only [List.map_cons, every, serve_bind, serve_map, serve_call, servers, onKey, hs,
      hon_bind, hon_map, map_bind, bind_map_left, Functor.map_map, ih]
    rfl

variable {H : ∀ q, R q}

theorem mem_each {α β} {f : α → Comp Q R β} {xs ys} (h : ys ∈ ((each f xs).eval H).support) :
    List.Forall₂ (fun x y => y ∈ ((f x).eval H).support) xs ys := by
  induction xs generalizing ys with
  | nil => simp [each] at h; subst h; exact .nil
  | cons x xs ih =>
    simp only [each, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨y, hy, l, hl, rfl⟩ := h
    exact .cons hy (ih hl)

theorem every_true {l : List (Comp Q R Bool)} (h : true ∈ ((every l).eval H).support) :
    ∀ c ∈ l, true ∈ (c.eval H).support := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [every, eval_bind, pure_def, eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff, Bool.true_eq, Bool.and_eq_true] at h
    obtain ⟨_, h1, _, h2, rfl, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨h1, ih h2⟩

theorem every_of {l : List (Comp Q R Bool)} (h : ∀ c ∈ l, ∀ b ∈ (c.eval H).support, b = true) :
    ∀ b ∈ ((every l).eval H).support, b = true := by
  induction l with
  | nil => simp [every]
  | cons c l ih =>
    intro b hb
    simp only [every, eval_bind, pure_def, eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hb
    obtain ⟨a, h1, r, h2, rfl⟩ := hb
    rw [h c (by simp) a h1, ih (fun c hc => h c (by simp [hc])) r h2]; rfl

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- If, under every hash function, all the requests are answered and `F` then gives outputs that
the server accepts, the forger wins whenever the key is usable. -/
theorem prober_wins {rs F xs} (hn : xs.Nodup) (hl : rs.length * S.nOut + 1 ≤ xs.length)
    (h : ∀ H sk pk, some (sk, pk) ∈ ((fresh S).eval H).support →
      (∀ x ∈ xs, ∃ o ∈ ((S.evaluate sk t x).eval H).support, o.2.isSome) →
      ∀ as, List.Forall₂ (fun r a => ∃ l, (l, a) ∈ ((S.blindEval sk t r).eval H).support) rs as →
      (∀ a ∈ as, a.isSome) ∧ ∀ x ∈ xs, ∀ y ∈ ((F pk (S.ref sk) as x).eval H).support,
        ∀ v ∈ ((S.verify sk t x y).eval H).support, v.2 = true) :
    (rom Q R).run (hon (usable S t xs)) true ≤ S.omuAdv (prober S (rom Q R) t rs F xs) := by
  classical
  let k : Option (S.SK × Bytes) → Comp Q R Bool
    | none => pure false
    | some (sk, pk) => do
      let as ← each (fun r => Prod.snd <$> S.blindEval sk t r) rs
      let ps ← each (fun x => (x, ·) <$> F pk (S.ref sk) as x) (xs.take (need S t rs))
      if S.OneMore (booked S t rs as { keys := 1 }) (0, t, ps) then
        every (ps.map fun io => Prod.snd <$> S.verify sk t io.1 io.2) else pure false
  have e : Prod.fst <$> serve S.servers (S.omu (prober S (rom Q R) t rs F xs)) {} =
      hon (fresh S >>= k) := by
    simp only [fresh, omu, prober, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call,
      servers, newSeed, hon_bind, hon_map, map_bind, bind_map_left, bind_assoc, pure_def, hon_pure,
      pure_bind']
    congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
    · simp [OneMore, k]; rfl
    simp only [k, note, Option.map_some, wrap_bind, serve_bind, hon_bind, bind_assoc]
    rw [serve_asks (sk := sk) (pk := pk) rfl]
    simp only [bind_map_left, wrap_alone, serve_map, serve_alone, Functor.map_map, pure_def,
      wrap_pure, serve_pure, pure_bind']
    congr 1; funext as; congr 1; funext ps
    split_ifs
    · rw [serve_every (sk := sk) (pk := pk) rfl]; simp
    · rfl
  rw [omuAdv, real, e, rom_run, rom_run, down_hon, down_hon,
    out_congr _ (fresh S) (g := fun a => defined S t xs a >>= fun _ => k a)
      fun a L => (out_drop ..).symm]
  have := pr_le_out (unif R) (fresh S >>= fun a => (a, ·) <$> defined S t xs a) (fun o => k o.1)
    (·.2 = true) (fun H ⟨a', b⟩ ha hb => ?_) []
  · simp only [bind_assoc, bind_map_left] at this
    refine le_trans (le_of_eq ?_) this
    rw [← pr_true_eq]
    simp only [usable, out, run_bind, run_map, Pr_map, PMF.map_bind, pr_bind_ex]
  simp only [eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    Prod.mk.injEq] at ha
  obtain ⟨a, ha, _, hd, rfl, rfl⟩ := ha
  obtain rfl : _ = true := hb
  rcases a with _ | ⟨sk, pk⟩; · simp [defined] at hd
  intro v hv
  simp only [k, eval_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨as, has, ps, hps, hv⟩ := hv
  replace has := mem_each has; replace hps := mem_each hps
  obtain ⟨h1, h2⟩ := h H sk pk ha (fun x hx => by
    simpa using every_true hd _ (List.mem_map_of_mem hx)) as (has.imp fun r a h => by simpa using h)
  obtain ⟨fst, snd⟩ : ps.map Prod.fst = xs.take (need S t rs) ∧
      ∀ io ∈ ps, io.2 ∈ ((F pk (S.ref sk) as io.1).eval H).support := by
    clear hv; generalize xs.take _ = l at hps
    induction hps with
    | nil => simp
    | cons h _ ih =>
      simp only [eval_map, PMF.mem_support_map_iff] at h
      obtain ⟨_, hy, rfl⟩ := h
      exact ⟨by simp [ih.1], List.forall_mem_cons.2 ⟨hy, ih.2⟩⟩
  obtain ⟨f1, f2, f3⟩ := after_facts (S := S) (t := t) rs { keys := 1 }
  have le : need S t rs ≤ xs.length :=
    le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by simpa using f3))) hl
  rw [booked_eq has.length_eq.symm h1, if_pos ⟨by simp [f1], by
    rw [← hps.length_eq, List.length_take_of_le le]; rfl,
    fst ▸ hn.sublist (List.take_sublist ..), by simp [f2]⟩] at hv
  refine every_of (fun c hc b hb => ?_) v hv
  obtain ⟨io, hio, rfl⟩ := List.mem_map.1 hc
  simp only [eval_map, PMF.mem_support_map_iff] at hb
  obtain ⟨v, hv, rfl⟩ := hb
  exact h2 _ (List.mem_of_mem_take (fst ▸ List.mem_map_of_mem hio)) _ (snd io hio) v hv

/-- A forger that sends no request and computes the function of the public key wins whenever the
key is usable. So a bound on `omuAdv` must carry a hardness assumption. -/
theorem fn_wins {x} (hc : ∀ H, S.Consistent H)
    (hv : ∀ H sk, ∃ o, (S.evaluate sk t x).eval H = PMF.pure o ∧ ∀ y ∈ o.2,
      ∀ v ∈ ((S.verify sk t x y).eval H).support, v.2 = true) :
    (rom Q R).run (hon (usable S t [x])) true ≤ S.omuAdv (prober S (rom Q R) t []
      (fun pk ref _ x => (·.getD []) <$> S.fn pk ref t x) [x]) := by
  refine prober_wins (by simp) (by simp) fun H sk pk hk hx as has => ⟨by cases has; simp, ?_⟩
  simp only [fresh, eval_bind, eval_map, eval_coin, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hk
  obtain ⟨s, hs, ⟨l, _⟩, hk, rfl⟩ := hk
  obtain ⟨o, e, h⟩ := hv H sk
  simp only [List.mem_singleton, forall_eq, eval_map, hc H s hs l sk pk hk, e, PMF.pure_map,
    PMF.mem_support_pure_iff, exists_eq_left] at hx ⊢
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
  simpa [hy] using h y hy

theorem each_cost {Q R α β} {f : α → Comp Q R β} {w n} (h : ∀ x, (f x).Cost w n) (xs : List α) :
    (each f xs).Cost w (xs.length * n) := by
  induction xs with
  | nil => exact .pure _ _
  | cons x xs ih => exact (h x).bind' (fun _ => ih.map _) (by simp [Nat.succ_mul]; omega)

end Sylvanite.Witness.Prober
