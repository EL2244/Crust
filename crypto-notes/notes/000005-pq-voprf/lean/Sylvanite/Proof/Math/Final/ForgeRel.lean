import Sylvanite.Proof.Math.Final.World
/-! The forger against the servers, step by step: the hash step and the final win. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (L : S.Last)
  (X : S.ClientSim) {M : Model Q R} {α β τ : Type} (H : ∀ q, R q)

/-- The state of the one-more game: the book and the servers. -/
abbrev OmuState (S' : Scheme Q R Leak) := Book × S'.Servers

/-- The servers of `S'`, with each call entered in the book. -/
noncomputable def entered (S' : Scheme Q R Leak) (q : Srv) (z : S'.OmuState) :
    Comp Q R (q.Ans Leak × S'.OmuState) :=
  (fun o => (o.1, S'.note z.1 q o.1, o.2)) <$> S'.servers q z.2

theorem serve_entered (S' : Scheme Q R Leak) (A : M.Adv Srv (Srv.Ans Leak) α) (b sv) :
    serve S'.servers (wrap S'.noted A b) sv =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve S'.entered A (b, sv) :=
  serve_wrap_of _ _ _ (fun q s => by simp [noted, entered, Functor.map_map]) A b sv

section ev
variable (S' : Scheme Q R Leak) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)

/-- A program of the forger, run against the servers under `H`. -/
noncomputable def ev (c : Forger M Leak α) (z : S'.OmuState) (t : τ) : PMF ((α × S'.OmuState) × τ) :=
  (serve S'.entered c z).run (M.at H e t₀).step t

variable {S' H e t₀}
theorem ev_pure (a : α) (z t) : ev H S' e t₀ (.pure a) z t = PMF.pure ((a, z), t) := rfl
theorem ev_bind (c : Forger M Leak α) (f : α → Forger M Leak β) (z t) :
    ev H S' e t₀ (c >>= f) z t =
      (ev H S' e t₀ c z t).bind fun o => ev H S' e t₀ (f o.1.1) o.1.2 o.2 := by
  unfold ev; rw [serve_bind]; exact run_bind ..
theorem ev_map (f : α → β) (c : Forger M Leak α) (z t) :
    ev H S' e t₀ (f <$> c) z t = (ev H S' e t₀ c z t).map fun o => ((f o.1.1, o.1.2), o.2) := by
  unfold ev; rw [serve_map]; exact run_map ..
theorem ev_hon (c : Comp Q R α) (z t) :
    ev H S' e t₀ (alone (hon c)) z t = (c.eval H).map fun a => ((a, z), t) := by
  unfold ev; rw [serve_alone]
  exact (run_map ..).trans (by rw [at_hon, PMF.map_comp]; rfl)
theorem ev_call (q : Srv) (z t) :
    ev H S' e t₀ (call q) z t = ((S'.entered q z).eval H).map (·, t) := by
  unfold ev; rw [serve_call]; exact at_hon ..
end ev

/-- What the forger and the servers hold of the keys `all`. -/
def namedOf (all : List S.Drawn) : List (Named Leak) :=
  all.map fun k => (([k.1], k.2.map fun k => (k.2.1, S.ref k.1)), k.2.map (·.2.2))
def keysOf (all : List S.Drawn) : List (Option (S.SK × Bytes)) :=
  all.map fun k => k.2.map fun k => (k.1, k.2.1)
/-- Key number `i`. -/
def nth (all : List S.Drawn) (i : ℕ) : Option S.Key := (all.map Prod.snd).getD i none

variable {S} in
theorem keysOf_get {all : List S.Drawn} {i k} (h : S.nth all i = some k) :
    (S.keysOf all)[i]? = some (some (k.1, k.2.1)) := by
  unfold nth at h; unfold keysOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  rw [List.getElem?_map]
  cases e : all[i]? <;> simp_all

/-- The test of `y` at `p` passes. -/
def Passes (all : List S.Drawn) (p : Triple) (y : Bytes) : Prop :=
  ∃ k l, S.nth all p.1 = some k ∧ Gives H (S.verify k.1 p.2.1 p.2.2 y) (l, true)

/-- The part of the relation that the hash step uses. `b` is the book of the one-more game. -/
structure InStep (all : List S.Drawn) (w : S.World X) (f : S.Forging X) (b : Book) : Prop where
  none : f.forgery = none
  open_ : w.fn.refused = false
  book : f.book = w.book
  fn : f.fn = w.fn
  live : f.live = w.keys.map (·.map fun k => (k.2.1, S.ref k.1))
  cnt : w.book.cnt = b.cnt
  given : b.given = []
  corrupt : ∀ i ∈ b.corrupt, i ∈ w.book.corrupt ∧ (w.keys.getD i .none).isSome
  idle : ∀ i t, w.keys.getD i .none = .none → w.book.cnt i t = 0
  found : f.found.map Prod.fst = w.fn.used
  nodup : w.fn.used.Nodup
  count : ∀ i t, (w.fn.used.countP fun u => (u.1, u.2.1) = (i, t)) ≤ w.book.cnt i t * S.nOut
  valid : ∀ o ∈ f.found, S.Passes H all o.1 o.2

/-- The forger holds a forgery that wins. -/
def Won (all : List S.Drawn) (f : S.Forging X) (b : Book) : Prop :=
  ∃ fg, f.forgery = some fg ∧ S.OneMore b fg ∧ ∀ io ∈ fg.2.2, S.Passes H all (fg.1, fg.2.1, io.1) io.2

variable {S L X H}

theorem live_getD {keys : List (Option S.Key)} (i : ℕ) :
    (keys.map (·.map fun k => (k.2.1, S.ref k.1))).getD i none =
      (keys.getD i none).map fun k => (k.2.1, S.ref k.1) :=
  List.getD_map (d := none) ..

theorem rand_fn {p f} {o : Bytes × Fn} (h : o ∈ (S.rand p f).support) :
    o.2.used = f.used ∧ o.2.refused = f.refused := by
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨rfl, rfl⟩

theorem rands_fn {i t xs f} {o : List Bytes × Fn} (h : o ∈ (S.rands i t xs f).support) :
    o.2.used = f.used ∧ o.2.refused = f.refused := by
  induction xs generalizing f o with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact ⟨(ih ho).1.trans (rand_fn ha).1, (ih ho).2.trans (rand_fn ha).2⟩

/-- A refused point completes a forgery. -/
theorem InStep.won {all w f b} (h : S.InStep X H all w f b) {i t x y}
    (hy : S.Passes H all (i, t, x) y) (hc : i ∉ b.corrupt) (hu : (i, t, x) ∉ w.fn.used)
    (hn : ¬ (w.fn.used.countP fun u => (u.1, u.2.1) = (i, t)) < w.book.cnt i t * S.nOut)
    {b' : Book} (e1 : b'.corrupt = b.corrupt) (e2 : b'.cnt = b.cnt) (e3 : b'.given = b.given) :
    S.Won X H all { f with forgery := some (i, t, (((i, t, x), y) :: f.found).filterMap fun o =>
      if (o.1.1, o.1.2.1) = (i, t) then some (o.1.2.2, o.2) else Option.none) } b' := by
  have mem : ∀ io, io ∈ ((((i, t, x), y) :: f.found).filterMap fun o : Triple × Bytes =>
      if (o.1.1, o.1.2.1) = (i, t) then some (o.1.2.2, o.2) else Option.none) →
      ((i, t, io.1), io.2) ∈ ((i, t, x), y) :: f.found := by
    intro io hio
    obtain ⟨⟨⟨a, b, c⟩, d⟩, ho, e⟩ := List.mem_filterMap.1 hio
    split_ifs at e with g
    cases e; cases g; exact ho
  refine ⟨_, rfl, ⟨e1 ▸ hc, ?_, ?_, by simp [e3, h.given]⟩, fun io hio => ?_⟩
  · have := h.count i t
    rw [List.length_filterMap_eq_countP, List.countP_cons, e2, ← h.cnt]
    rw [← h.found, List.countP_map] at this hn
    have e : (f.found.countP fun o : Triple × Bytes => (if (o.1.1, o.1.2.1) = (i, t) then
        some (o.1.2.2, o.2) else Option.none).isSome) =
        f.found.countP ((fun u : Triple => decide ((u.1, u.2.1) = (i, t))) ∘ Prod.fst) :=
      List.countP_congr fun o _ => by split_ifs with g <;> simp_all
    rw [e]; simp only [if_true, Option.isSome_some]; omega
  · have nd : ((((i, t, x), y) :: f.found).map Prod.fst).Nodup := by
      rw [List.map_cons, h.found]; exact List.nodup_cons.2 ⟨hu, h.nodup⟩
    dsimp only
    rw [List.map_filterMap]
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_map.1 nd)
    rintro ⟨⟨a, b, c⟩, d⟩ ⟨⟨a', b', c'⟩, d'⟩ ne u hu u' hu' rfl
    split_ifs at hu hu' with g g' <;> simp_all
  · rcases List.mem_cons.1 (mem io hio) with e | e
    · cases e; exact hy
    · exact h.valid _ e

variable {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ : τ} {S' : Scheme Q R Leak}

theorem look_eq (all : List S.Drawn) (nm : Bytes) : look (all.map Prod.snd) nm =
    (((S.namedOf all).map Prod.snd).idxOf? (some nm)).bind fun i => (S.nth all i).map (·.1, i) := by
  unfold look find namedOf nth
  simp only [List.map_map, Function.comp_def]
  congr 1; funext i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases all[i]? <;> simp [Option.map_map, Function.comp_def]

theorem nth_of_idx {all : List S.Drawn} {nm i}
    (h : ((S.namedOf all).map Prod.snd).idxOf? (some nm) = some i) : ∃ k, S.nth all i = some k := by
  obtain ⟨hi, e, -⟩ := List.idxOf?_eq_some_iff.1 h
  simp only [namedOf, List.getElem_map, Option.map_eq_some_iff] at e
  obtain ⟨k, e, -⟩ := e
  refine ⟨k, ?_⟩
  simp only [namedOf, List.length_map] at hi
  simp [nth, List.getD_eq_getElem?_getD, hi, e]

/-- The hash step. `check` says how the servers answer a test. Either the forger has won, or the answers are
equal, the states stay in step, and only `fn` and `fp` of the world and `fn` and `found` of the forger have
changed. -/
theorem hash_step (hL : S.LastLaws L H) {all w f} {z : S'.OmuState} (h : S.InStep X H all w f z.1)
    (check : ∀ i t x y k, S.nth all i = some k → (S'.entered (.check i t x y) z).eval H =
      ((S.verify k.1 t x y).eval H).map fun r =>
        (([r.1], r.2), { z.1 with tested := (i, t, x) :: z.1.tested }, z.2))
    (q : Q) (t : τ) :
    Lift (fun o o' => o'.2 = t ∧ o'.1.2.2 = z.2 ∧ (S.Won X H all o'.1.1.2 o'.1.2.1 ∨
        (o.1 = o'.1.1.1 ∧ S.InStep X H all o.2 o'.1.1.2 o'.1.2.1 ∧ o'.1.2.1.seen = z.1.seen ∧
          (∃ g fp, o.2 = { w with fn := g, fp := fp }) ∧
          ∃ g fd, o'.1.1.2 = { f with fn := g, found := fd }))) 0
      ((S.hashW L X (S.ahead .out true all) q w).eval H)
      (ev H S' e t₀ (S.forgeHash L X (S.namedOf all) q f) z t) := by
  have same : ∀ fp ts, Lift (fun o o' => o'.2 = t ∧ o'.1.2.2 = z.2 ∧ (S.Won X H all o'.1.1.2 o'.1.2.1 ∨
        (o.1 = o'.1.1.1 ∧ S.InStep X H all o.2 o'.1.1.2 o'.1.2.1 ∧ o'.1.2.1.seen = z.1.seen ∧
          (∃ g fp, o.2 = { w with fn := g, fp := fp }) ∧
          ∃ g fd, o'.1.1.2 = { f with fn := g, found := fd }))) 0
      (PMF.pure (H q, ({ w with fp := fp } : S.World X)))
      (PMF.pure (((H q, f), (({ z.1 with tested := ts }, z.2) : S'.OmuState)), t)) :=
    fun fp ts => Lift.pure ⟨rfl, rfl, .inr ⟨rfl, { h with }, rfl, ⟨_, _, rfl⟩, _, _, rfl⟩⟩
  unfold hashW forgeHash
  rw [ev_bind, ev_hon, eval_ask, PMF.pure_map, PMF.pure_bind]
  rcases L.parse q with _ | ⟨nm, tg, x⟩
  · simpa [ev_pure, PMF.pure_map] using same w.fp z.1.tested
  dsimp only [ahead]
  rw [look_eq]
  rcases hi : ((S.namedOf all).map Prod.snd).idxOf? (some nm) with _ | i
  · simpa [ev_pure, PMF.pure_map] using same w.fp z.1.tested
  obtain ⟨k, hk⟩ := nth_of_idx hi
  obtain ⟨o, ho, -, l, l', ok, -, -, -, -, hv⟩ := hL.point k.1 tg x
  obtain ⟨l'', hv, -⟩ := hv (L.out q (H q))
  simp only [Option.bind_some, hk, Option.map_some]
  rw [ev_bind, ev_call, check i tg x _ k hk, hv, eval_bind, ho]
  simp only [PMF.pure_map, PMF.pure_bind]
  rcases o with _ | q'
  · simpa [ev_pure, PMF.pure_map] using same w.fp _
  simp only [if_true, eval_bind, eval_map, eval_ask, PMF.pure_map, PMF.pure_bind, Option.map_some]
  by_cases c : some (L.out q' (H q')) = some (L.out q (H q))
  swap
  · simpa [c, ev_pure] using same _ _
  have hy : S.Passes H all (i, tg, x) (L.out q (H q)) := ⟨k, l'', hk, by simpa [c] using hv⟩
  simp only [c, not_true, if_false, decide_true, Bool.not_true, Bool.false_eq_true]
  have hpay : ∀ fp, S.pay { w with fp := fp } (i, tg, x) = S.pay w (i, tg, x) := fun _ => rfl
  simp only [hpay]
  generalize (w.fp || _) = fp
  have hlive : (f.live.getD i none).isSome = (w.keys.getD i none).isSome := by
    rw [h.live, live_getD, Option.isSome_map]
  rw [hlive]
  by_cases c1 : (w.keys.getD i none).isSome ∧ (i ∈ w.book.corrupt ∨ (i, tg, x) ∈ w.fn.used)
  · have hp : S.pay w (i, tg, x) = (true, w.fn) := by
      rw [pay, if_neg (by rw [← Option.not_isSome, c1.1]; decide), if_pos c1.2]
    rw [hp, if_pos c1.1, ev_bind, ev_hon, limited, h.book, h.fn, if_pos c1.2]
    simp only [reduceCtorEq, Bool.not_true, Bool.false_eq_true, and_false, or_self, if_false,
      eval_map, eval_coin, PMF.map_comp, PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    refine Lift.bind_same _ fun o ho => ?_
    obtain ⟨u1, u2⟩ := rand_fn ho
    simp only [Function.comp_def, Prod.map, id, u1, if_true]
    exact Lift.pure ⟨rfl, rfl, .inr ⟨rfl, { h with
      open_ := u2.trans h.open_, book := rfl, fn := rfl, found := h.found.trans u1.symm
      nodup := u1 ▸ h.nodup, count := u1 ▸ h.count }, rfl, ⟨_, _, rfl⟩, _, _, by rw [← h.book]⟩⟩
  by_cases c2 : (w.keys.getD i none).isSome ∧
      (w.fn.used.countP fun u => (u.1, u.2.1) = (i, tg)) < w.book.cnt i tg * S.nOut
  · have c3 := fun m => c1 ⟨c2.1, m⟩
    have hp : S.pay w (i, tg, x) = (true, { w.fn with used := (i, tg, x) :: w.fn.used }) := by
      rw [pay, if_neg (by rw [← Option.not_isSome, c2.1]; decide), if_neg c3, if_pos c2.2]
    rw [hp, if_pos c2.1, ev_bind, ev_hon, limited, h.book, h.fn, if_neg c3, if_pos c2.2]
    simp only [reduceCtorEq, Bool.not_true, Bool.false_eq_true, and_false, or_self, if_false,
      eval_map, eval_coin, PMF.map_comp, PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    refine Lift.bind_same _ fun o ho => ?_
    obtain ⟨u1, u2⟩ := rand_fn ho
    dsimp only at u1 u2
    simp only [Function.comp_def, Prod.map, id, u1, List.cons_ne_self, if_false]
    refine Lift.pure ⟨rfl, rfl, .inr ⟨rfl, { h with
      open_ := u2.trans h.open_, book := rfl, fn := rfl, found := by simp [u1, h.found]
      nodup := u1 ▸ List.nodup_cons.2 ⟨fun m => c3 (.inr m), h.nodup⟩, count := fun j t' => ?_
      valid := List.forall_mem_cons.2 ⟨hy, h.valid⟩ }, rfl, ⟨_, _, rfl⟩, _, _, by rw [← h.book]⟩⟩
    have := h.count j t'
    dsimp only
    rw [u1, List.countP_cons]
    split_ifs with g
    · obtain ⟨rfl, rfl⟩ : i = j ∧ tg = t' := by simpa using g
      exact c2.2
    · exact this
  have won := h.won hy (fun m => c1 ⟨(h.corrupt i m).2, .inl (h.corrupt i m).1⟩) (fun m => by
      by_cases hl : (w.keys.getD i none).isSome
      · exact c1 ⟨hl, .inr m⟩
      have c0 := h.count i tg
      rw [h.idle i tg (by simpa using hl), zero_mul, Nat.le_zero, List.countP_eq_zero] at c0
      simpa using c0 _ m) (fun m => by
      by_cases hl : (w.keys.getD i none).isSome
      · exact c2 ⟨hl, m⟩
      simp [h.idle i tg (by simpa using hl)] at m)
    (b' := { z.1 with tested := (i, tg, x) :: z.1.tested }) rfl rfl rfl
  refine Lift.of_forall fun a _ o ho => ?_
  by_cases hl : (w.keys.getD i none).isSome
  · rw [if_pos hl, ev_bind, ev_hon, limited, h.book, h.fn, if_neg fun m => c1 ⟨hl, m⟩,
      if_neg fun m => c2 ⟨hl, m⟩] at ho
    simp only [pure_def, eval_pure, PMF.pure_map, PMF.pure_bind, ev_pure,
      PMF.mem_support_pure_iff] at ho
    subst ho
    exact ⟨rfl, rfl, .inl (by simpa only [h.book, h.fn] using won)⟩
  · rw [if_neg hl] at ho
    simp only [pure_def, pure_bind', ev_pure, PMF.mem_support_pure_iff] at ho
    subst ho
    exact ⟨rfl, rfl, .inl won⟩

end Sylvanite.Final.Scheme
