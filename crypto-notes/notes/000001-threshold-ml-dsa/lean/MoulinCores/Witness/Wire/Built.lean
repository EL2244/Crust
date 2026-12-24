import MoulinCores.Proof.Wire.Built.Whole
import MoulinCores.Witness.Wire.FirstSigns
import MoulinCores.Witness.Wire.Wins
import Common.KeyOnly.Proof.OneMore

/-! # The built messages: their forms are true, honest parties sign, and the games can be won -/
noncomputable section
namespace MoulinCores.Wire.First.Built.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical Ends Outer First.Witness
variable {p : Profile} {R : Rings p} {α : Type} (panel : p.Crew → Finset p.Party) (C' : Finset p.Party) (N : Counts) (key : Key)

/-- The products of the bits of a cell give its cell bits, the 64 places sum to the place of the empty product, and `Γ` follows from 128 places. -/
theorem forms {β : Type} [CommRing β] : (∀ n c : Fin 64, cells 1 (fun a : Fin 64 => if a.val &&& n.val = a.val then (1 : β) else 0) c = if c = n then 1 else 0) ∧
    (∀ (e : β) g, ∑ c, cells e g c = e) ∧ ∀ s : Vec 5 ℤ, spread (cross s s) = cross s s := by
  refine ⟨cells_true, sum_cells, fun s => funext fun i => ?_⟩
  rw [spread]; split_ifs with a b
  · rfl
  · obtain rfl : i = 128 := Fin.ext b
    have := odd_of_conj (conj_cross s) (i := 128) (by decide)
    rw [show (-128 : Fin 256) = 128 by decide] at this; omega
  · rw [odd_of_conj (conj_cross s) (by rintro rfl; simp at a), neg_neg]
/-- The shares of the openers of a place sum to the public term. -/
theorem shares (ok : p.Ok) (back : ∀ v, R.prLow (R.upLow v) = v) (q : List (Request p)) (μ) {n r} (hr : q[n]? = some r) (i κ) (l : Place) :
    ∑ j ∈ p.openers r.crew (p.slot l), share R q μ (p.stage (p.slot l)) (.act n (.open i j κ)) l = μ (n, i) l := by
  simp only [share, hr, Option.elim_some, true_and]
  rw [sum_congr rfl fun j hj => if_pos hj, ← map_sum, ← sum_mul,
    SeedEngine.Points.sum_weight _ _ (card_pos.1 (by have := (ok.openers r.crew (p.slot l)).2; omega)), one_mul, back]

/-! ## A coordinator for the model, on built messages -/
abbrev Notes (p : Profile) := List (Request p) × (Name → Vec 6 Fq)
def unstrip (q : List (Request p)) (μ : Name → Vec 6 Fq) (x : Call p) : (l : Label R) × l.Msg → (l : Label R) × l.Msg
  | ⟨.stage a s v, m⟩ => ⟨.stage a s v, m.1 + share R q μ s x, m.2⟩
  | m => m
/-- It adds the share of the public term to each message of a stage, and takes the term off each reply. -/
def undo : (x : Bytes ⊕ Move R) → Notes p → Player R (Two (fun _ => Out) Move.Reply x × Notes p)
  | .inr (.call (.act n (.tell i j ψ D)) named pool reply), u => (·, u) <$> pass (.inr (.call (.act n (.tell i j (ψ - u.2 (n, i)) D)) named pool reply))
  | .inr (.call x named pool reply), u => (fun o : Said R x.Reply => ((o.1, o.2.1.map (unstrip (proposed u.1 x) u.2 x), o.2.2),
      proposed u.1 x, moves u.2 x o.1)) <$> pass (.inr (.call x named pool reply))
  | x, u => (·, u) <$> pass x
/-- An honest run on built messages, under a key and with no corrupt party. -/
def run (named : ℕ → Named R) (v : Choices p) (msg : Bytes) : Code R (Option Sig × State R) :=
  (fun r => (r.1.1, r.2.1)) <$> ((First.Witness.onMessages panel named v msg).serve undo ([], 0)).serve (hostL panel ∅ C' N key) ({}, 0)
/-- The tables that a build reads from `g`. -/
def readOf (g : (z : Table R) → z.Val) : (z : Table R) → z.Val
  | .hands (.pool n) => fun h l => (spread (g (.hands (.pool n)) h l).1, (g (.hands (.pool n)) h l).2)
  | .hands (.kit κ) => fun h l => let t := g (.hands (.kit κ)) h l; (t.1, cells (g (.hands (.pool κ.1)) h l).2.2 t.2.1, t.2.2)
  | z => g z

def refit : (x : Bytes ⊕ Move R) → Player R (Two (fun _ => Out) Move.Reply x)
  | .inr (.call x named pool reply) => pass (.inr (.call x (fun i => fit (named i)) pool reply))
  | .inr (.deposit j y named) => pass (.inr (.deposit j y fun i => fit (named i)))
  | x => pass x
theorem refit_clerk (named : ℕ → Named R) (v : Choices p) (msg : Bytes) :
    (First.Witness.onMessages panel named v msg).via refit = First.Witness.onMessages panel (fun i => fit (named i)) v msg := by
  simp only [First.Witness.onMessages, via_map, via_serve]
  refine congrArg (fun g => Prod.fst <$> Prog.serve g _ _) (funext₂ ?_)
  rintro (z | x) T
  · rfl
  · cases x with
    | act n x =>
      cases x with
      | ask i => simp only [clerk, respond, collect, takeOff, via_map, via_bind, via_mapM, via_each, play, via_call, via_pure]; rfl
      | _ => rfl
    | _ => rfl
theorem unstrip_strip (q : List (Request p)) (μ x) (m : Option ((l : Label R) × l.Msg)) : (m.map (strip q μ x)).map (unstrip q μ x) = m := by
  rcases m with _ | ⟨l, m⟩
  · rfl
  · cases l <;> simp [strip, unstrip]
theorem ends_via {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {Φ : α → Prop} {c : Prog Q A α} (h : Outer.Ends Φ c) (g : (x : Q) → Prog Q' A' (A x)) :
    Outer.Ends Φ (c.via g) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact (Outer.Ends.seq_iff (g x) _).2 (Outer.Ends.all (fun r => ih r (h r)) _)
theorem move_facts (x named pool reply) (s : State R) :
    Outer.Ends (fun o => o.2.desk.book.requests = proposed s.desk.book.requests x ∧ ∀ n i j ψ D, x = .act n (.tell i j ψ D) → o.1.2.1 = none)
      (First.move panel ∅ C' N key (.call x named pool reply) s) := by
  rw [Ends.move_call]
  split_ifs with h
  · refine (Outer.Ends.seq_iff _ _).2 (((goes_of_ends (key := key) (step_requests ∅ N x s.desk.book) s.vault).ends Ends.hashWith).mono fun o e => ?_)
    have b := (congrArg Book.requests (note_stays s.desk named pool o.1.2 x o.1.1).1).trans e
    dsimp only
    rcases t : toSend o.1.2 _ with _ | ⟨⟨j, l⟩, r⟩
    · rcases testing o.1.2 x o.1.1 with _ | ⟨a, j, v⟩
      · exact ⟨b, fun _ _ _ _ _ _ => rfl⟩
      · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨b, fun _ _ _ _ _ _ => rfl⟩) _)
    · refine (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨b, ?_⟩) _)
      rintro n i j ψ D rfl
      obtain ⟨⟨_ | _, _⟩, _⟩ := o <;> cases t
  · cases x with
    | propose r => exact (h trivial).elim
    | _ => exact ⟨rfl, fun _ _ _ _ _ _ => rfl⟩
theorem moves_tell (μ : Name → Vec 6 Fq) (n i) (j : p.Party) (ψ D r) : moves μ (.act n (.tell i j ψ D)) r = μ := by cases r <;> rfl
def Tie (t : Notes p × Left R) : Prop := t.1.1 = t.2.1.desk.book.requests ∧ t.1.2 = t.2.2
theorem step (x : Bytes ⊕ Move R) (t : Notes p × Left R) (h : Tie t) :
    let c := (fun r => (r.1.1, r.1.2, r.2)) <$> (undo x t.1).serve (hostL panel ∅ C' N key) t.2
    ((fun r => (r.1, r.2.2.1)) <$> c).Same (((refit x).serve (gameHost panel ∅ C' N key) t.2.1).via read) ∧ Outer.Ends (fun r => Tie r.2) c := by
  obtain ⟨⟨q, μ⟩, s, _⟩ := t
  obtain ⟨rfl, rfl⟩ : q = s.desk.book.requests ∧ μ = _ := h
  have go (x : Call p) (named pool reply) (e₁ : undo (.inr (.call x named pool reply)) (s.desk.book.requests, μ) = (fun o : Said R x.Reply =>
        ((o.1, o.2.1.map (unstrip (proposed s.desk.book.requests x) μ x), o.2.2), proposed s.desk.book.requests x, moves μ x o.1)) <$>
        pass (.inr (.call x named pool reply)))
      (e₂ : hostL panel ∅ C' N key (.inr (.call x named pool reply)) (s, μ) = goL panel ∅ C' N key named pool reply (s, μ) x) :
      let c := (fun r => (r.1.1, r.1.2, r.2)) <$> (undo (.inr (.call x named pool reply)) (s.desk.book.requests, μ)).serve (hostL panel ∅ C' N key) (s, μ)
      ((fun r => (r.1, r.2.2.1)) <$> c).Same (((refit (.inr (.call x named pool reply))).serve (gameHost panel ∅ C' N key) s).via read) ∧
        Outer.Ends (fun r => Tie r.2) c := by
    have en := ends_via (move_facts panel C' N key x (fun i => fit (named i)) pool reply s) read
    simp only [e₁, refit, pass, serve_map, serve_call, e₂, gameHost, goL, Functor.map_map]
    refine ⟨?_, (Outer.Ends.map_iff _ _).2 (en.mono fun o e => ⟨e.1.symm, rfl⟩)⟩
    rw [map_eq_pure_bind]
    conv => enter [2]; rw [← bind_pure (Prog.via ..)]
    exact en.same fun o e => .of_eq (by simp only [dress, e.1, unstrip_strip])
  rcases x with z | z | ⟨x, named, pool, reply⟩ | ⟨j, y, named⟩ | ⟨a, j, e⟩
  · exact ⟨.refl _, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨.refl _, fun _ => ⟨rfl, rfl⟩⟩
  · cases x with
    | act n x =>
      cases x with
      | tell i j ψ D =>
        have en := ends_via (move_facts panel C' N key (.act n (.tell i j ψ D)) (fun i => fit (named i)) pool reply s) read
        simp only [undo, refit, pass, serve_map, serve_call, hostL, gameHost, move, Functor.map_map]
        rw [show ψ - μ (n, i) + μ (n, i) = ψ from sub_add_cancel ..]
        refine ⟨?_, (Outer.Ends.map_iff _ _).2 (en.mono fun o e => And.intro e.1.symm (moves_tell μ n i j _ D o.1.1).symm)⟩
        rw [map_eq_pure_bind]
        conv => enter [2]; rw [← bind_pure (Prog.via ..)]
        refine en.same fun ⟨⟨r, m, ok⟩, s'⟩ e => .of_eq ?_
        obtain rfl : m = none := e.2 _ _ _ _ _ rfl
        rfl
      | _ => exact go _ named pool reply rfl rfl
    | _ => exact go _ named pool reply rfl rfl
  · simp only [undo, refit, pass, serve_map, serve_call, hostL, gameHost, move, Functor.map_map, id_map']
    refine ⟨.refl _, (Outer.Ends.map_iff _ _).2 (ends_via ?_ _)⟩
    simp only [First.move]; split_ifs
    · exact (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
    · exact ⟨rfl, rfl⟩
  · simp only [undo, refit, pass, serve_map, serve_call, hostL, gameHost, move, Functor.map_map, id_map']
    refine ⟨.refl _, (Outer.Ends.map_iff _ _).2 (ends_via ?_ _)⟩
    simp only [First.move]; split
    · split_ifs
      · exact ⟨rfl, rfl⟩
      · exact (Outer.Ends.seq_iff _ _).2 (Outer.Ends.all (fun _ => ⟨rfl, rfl⟩) _)
    · exact ⟨rfl, rfl⟩
/-- **The run on built messages is the run of the model,** on the fitted points and the tables that the build reads. -/
theorem same_run (H : Bytes → Out) (g : (z : Table R) → z.Val) (named : ℕ → Named R) (v : Choices p) (msg : Bytes) :
    fixed (oracles H g) (run panel C' N key named v msg) =
      fixed (oracles H (readOf g)) (played panel C' N key (First.Witness.onMessages panel (fun i => fit (named i)) v msg)) := by
  have a := serve_abs_inv (fun t : Notes p × Left R => t.2.1) Tie (h := fun x s => ((refit x).serve (gameHost panel ∅ C' N key) s).via read) (step (R := R) panel C' N key) (First.Witness.onMessages panel named v msg) (([], 0), {}, 0) ⟨rfl, rfl⟩
  have b : played panel C' N key (First.Witness.onMessages panel (fun i => fit (named i)) v msg) =
      ((First.Witness.onMessages panel named v msg).via refit).serve (gameHost panel ∅ C' N key) {} := by
    rw [refit_clerk, First.Witness.played]
    refine congrArg (fun g => Prog.serve g _ _) (funext₂ ?_)
    rintro (x | x) s <;> rfl
  rw [b, ← KeyOnly.fixed_via (g := oracles H g) read (oracles H (readOf g)), serve_via, via_serve, ← a.fixed_eq, run, serve_serve_pair,
    Functor.map_map]
  rintro (z | _ | _ | y | _ | _ | _ | _)
  iterate 3 rfl
  · cases y <;> rfl
  all_goals rfl
/-- **Honest parties sign on built messages,** under the premises and tests of `SignsOnMessages`. -/
theorem signs (ε : ℝ) (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (named : ℕ → Named R) (msg : Bytes) (hv : Runs key N v)
    (hR : Ok R panel ε) (hC : #C' = p.f) (h5 : 5 ≤ p.r) (h13 : p.r ≤ 13) : ∀ r ∈ (fixed (oracles H g) (run panel C' N key named v msg)).support,
    let V := r.2.vault; let t := V.tries (2, 0)
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
    msg ∈ r.2.desk.book.signed ∧ (Admitted c → (∀ i, p.Inside i (V.low key (2, 0) c i)) →
      (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - t.noise.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1 = some σ ∧ Valid H key.pub.pk msg σ) := by
  rw [same_run]; exact signsOnMessages p R panel ε C' H _ key N v _ msg hv hR hC h5 h13
/-- **Each event on the signature is at least as likely on built messages as on the ideal steps.** -/
theorem asOften (ε : ℝ) (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (named : ℕ → Named R) (msg : Bytes)
    (E : Sig → List Bytes → Vault p → Prop) (ok : p.Ok) (hR : Ok R panel ε) (hC : #C' = p.f) (hN : 1 ≤ N.tests)
    (hu : ∑ j ∈ p.signers v.crew, v.points.unit j = 1) :
    (honestRun H key N v msg).toOuterMeasure {r | ∃ σ, r.1.1 = some σ ∧ E σ r.1.2.signed r.2} ≤
      (fixed (oracles H g) (run panel C' N key named v msg)).toOuterMeasure {r | ∃ σ, r.1 = some σ ∧ E σ r.2.desk.book.signed r.2.vault} := by
  rw [same_run]; exact First.Witness.asOften p R panel ε C' H _ key N v _ msg E ok hR hC hN hu

open Wire.Witness.Wins in
/-- **Both built games can be won,** with a chance of at least 0.6 for a forger with no bound on its work. -/
theorem winnable (C : Finset p.Party) : 0.6 ≤ Pr (game panel C C' N (thief R)) ∧ 0.6 ≤ Pr (Wire.Built.game C C' N (Wire.Witness.thief R)) := by
  refine ⟨(pr_game ?_).2, (pr_game ?_).2⟩
  · rw [game_eq']
    simp only [aside_sample, Ends.aside_then]
    refine Prog.Same.right _ fun key => ?_
    have e : (hostL (R := R) panel C C' N key (.inr (.call .key (fun _ => {}) 0 0)) ({}, 0)).Same
        (pure ((shown key, none, False), { desk := { book := { key := shown key, keyed := True } } }, 0)) := by
      simp only [hostL, move, Ends.move_call]
      rw [if_pos (by trivial), via_bind, (calm_early ..).via]
      exact (((key_step _ C N key _).left _).map _).trans (.refl _)
    refine ((one_call First.Table.law (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
    rw [bind_map_left]; rfl
  · rw [Wire.Built.game_eq']
    refine Prog.Same.right _ fun key => ?_
    have e : (Wire.Built.builtHost (R := R) C C' N key (.inr (.call .key default fun _ _ => (0, default, 0))) (({}, {}, 0), 0)).Same
        (pure ((shown key, none), ({ book := { key := shown key, keyed := True } }, {}, 0), 0)) := by
      simp only [Wire.Built.builtHost, Wire.Built.move, Outer.move_call]
      rw [if_pos (by trivial)]
      exact (((key_step _ C N key _).left _).map _).trans (.refl _)
    refine ((one_call Wire.Table.law (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
    rw [bind_map_left]; rfl

end MoulinCores.Wire.First.Built.Witness
