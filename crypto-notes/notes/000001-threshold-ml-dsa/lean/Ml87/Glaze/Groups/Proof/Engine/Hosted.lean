import Ml87.Glaze.Joined.Proof.Counts
import Ml87.Glaze.Groups.Proof.Engine.Below
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Hosted` for keys on small groups.
/-! # Hosts that draw as the machines do -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Moulin.Engine (Setup Face Mode World Crs Top Mid)
attribute [local irreducible] Prog.Same

section
variable {Γ : Setting} {τ : Testing} {S S' : Session Γ} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {Q θ X Y : Type} {R : Q → Type} {start : PMF (θ × X × S'.State)}
  {ν : (x : S.Net) → θ × X × S'.State → PMF (S.Reply x × θ × X × S'.State)} {own : Party Γ.ρ → (x : Run Γ) → θ → x.Ans × θ} {H : (q : Q) → Y → Oracles Γ (R q × Y)}
  {mk : X → Config (scheme₂ Γ τ S') → Y} {move : (y : Move (scheme₂ Γ τ S')) → Prog Q R y.Reply} {net : (x : S.Net) → θ → Prog Q R (S.Reply x × θ)}
/-- A relayed game is the game of a machine, where the host draws as the machine does on states with `Inv`. -/
theorem relayed_inv {Inv : θ → X → Prop} (hS : S'.late = true)
    (hm : ∀ y x g, (∀ c z, y ≠ .ideal c (.inl z)) → ((move y).serve H (mk x g)).Same ((fun r => (r.1, mk x r.2)) <$> (model₂ Γ τ S' Qa Qs).answer y g))
    (hn : ∀ y t x g, Inv t x → g.log.Corrupt = (· ∈ C) → ((net y t).serve H (mk x g)).Same
      ((fun r => ((r.1, r.2.1), mk r.2.2.1 { g with shared := (r.2.2.2, g.shared.2) })) <$> sample (ν y (t, x, g.shared.1))))
    (hi : ∀ y z, Inv z.1 z.2.1 → ∀ r ∈ (ν y z).support, Inv r.2.1 r.2.2.1) (ho : ∀ i y t x, Inv t x → Inv (own i y t).2 x)
    {α : Type} (p : Prog (Move (scheme₂ Γ τ S)) Move.Reply α) (t x pub st z) (h₀ : Inv t x) :
    Like (fun a b => a.1.1 = b.1 ∧ ∃ x g, a.2 = mk x g ∧ g.log = relog S' b.2.1 ∧ x = b.2.2.2.1.2.1)
      ((p.serve (relaying C move net own) t).serve H (mk x ⟨⟨pub, C.toList.map .corrupt⟩, st, z, {}⟩))
      (p.serve ((stacked S' C start ν own).answer τ C Qa Qs) (first τ C pub, st, (t, x, z), {})) := by
  let m := stacked S' C start ν own
  let J (t : θ) (x : X) (z : S'.State) (z' : m.σ) : Prop := z' = (t, x, z)
  rw [serve_serve_pair]
  refine Like.mapL ((Like.serve (I := fun (a : θ × Y) (u : Hall τ S m.σ) => ∃ x g, a.2 = mk x g ∧ Inv a.1 x ∧ Fitted C (J a.1 x) g u) ?_ p
    ⟨x, _, rfl, h₀, fitted_first rfl⟩).mono fun a b ⟨e, x, g, e', _, h⟩ => ⟨e, x, g, e', h.log, (congrArg (·.2.1) (show b.2.2.2.1 = (a.2.1, x, g.shared.1) from h.session)).symm⟩)
  rintro y ⟨t, _⟩ u ⟨x, g, rfl, iv, h⟩
  have pass {y' : Move (scheme₂ Γ τ S')} {β : Type} {f : y'.Reply → β} {q : Oracles Γ (β × Hall τ S m.σ)} (ne : ∀ c z, y' ≠ .ideal c (.inl z))
      (k : Like (fun a b => f a.1 = b.1 ∧ Fitted C (J t x) a.2 b.2) ((model₂ Γ τ S' Qa Qs).answer y' g) q) :
      Like (fun (a : β × θ × Y) b => a.1 = b.1 ∧ ∃ x g, a.2.2 = mk x g ∧ Inv a.2.1 x ∧ Fitted C (J a.2.1 x) g b.2)
        ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (f r, t)) <$> move y').serve H (mk x g)) q := by
    rw [serve_map, Functor.map_map]
    exact Like.mapL <| .left (hm y' x g ne) <| Like.mapL (k.mono fun a b v => ⟨v.1, x, _, rfl, iv, v.2⟩)
  rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y | y | y⟩
  · exact pass (f := id) (fun _ _ e => by cases e) (h.oracle y)
  · refine pass (f := id) (fun _ _ e => by cases e) (h.step hS (fun i hi y z z' e => ?_) i run y)
    subst e; simp only [m, if_neg hi]
    exact .mapR (.self _ fun _ _ => ⟨rfl, rfl⟩)
  · exact .pure ⟨rfl, x, g, rfl, iv, h⟩
  · simp only [relaying, Machine.answer, Machine.ideal]
    split
    swap; · exact .pure ⟨rfl, x, g, rfl, iv, h⟩
    rw [serve_map, Functor.map_map, show u.2.2.1 = (t, x, g.shared.1) from h.session]
    exact Like.map <| .left (hn y t x g iv h.bad) <| Like.mapL <| .sample <| .mapR <| .self _ fun r hr => ⟨rfl, _, _, rfl, hi y (t, x, g.shared.1) iv r hr, h.log, h.bad, h.state, rfl, h.board⟩
  · simp only [relaying, Machine.answer, Machine.ideal, serve_pure, map_pure]
    split
    swap; · exact .pure ⟨rfl, x, g, rfl, iv, h⟩
    next ok =>
    refine Like.mapR (.sure fun b hb => ?_)
    rcases c with _ | i
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
      exact ⟨rfl, x, g, rfl, iv, h.log, h.bad, h.state, h.session, h.board⟩
    · simp only [Option.elim, m, if_pos (ok i rfl), show u.2.2.1 = (t, x, g.shared.1) from h.session] at hb
      obtain ⟨_, hb', rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hb'
      exact ⟨rfl, x, g, rfl, ho i y t x iv, h.log, h.bad, h.state, rfl, h.board⟩
  · exact pass (f := id) (fun _ _ e => by cases e) (h.posted c y)
end

section
variable {Q Q' O σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} {RO : O → Type}
theorem serve_law_on {k : (x : Q) → τ → Prog O RO (R x × τ)} {h : (x : Q) → σ → PMF (R x × σ)} (φ : σ → τ) {c : Q → Bool} {Inv : σ → Prop}
    (e : ∀ x u, c x = false → Inv u → (k x (φ u)).Same ((fun r => (r.1, φ r.2)) <$> sample (h x u))) (hi : ∀ x u, Inv u → ∀ r ∈ (h x u).support, Inv r.2)
    {p : Prog Q R α} (hp : Law.Calls c p 0) {u : σ} (hu : Inv u) : (p.serve k (φ u)).Same ((fun r => (r.1, φ r.2)) <$> sample (lawWith h p u)) := by
  induction p generalizing u with
  | ret a => exact sure (a, u) fun r => (r.1, φ r.2)
  | draw l f ih =>
    rw [Prog.draw_eq, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq]
    exact (Prog.Same.sample_right _ fun b hb => ih b (hp b hb) hu).trans (Prog.Same.sample_bind l _ fun r : α × σ => pure (r.1, φ r.2)).symm
  | ask x f ih =>
    have m : c x = false := by have := hp.1; cases q : c x <;> simp_all
    rw [Prog.ask_eq, serve_seq, serve_call, lawWith_call_seq]
    refine ((e x u m hu).left _).trans ?_
    rw [bind_map_left]
    exact (Prog.Same.sample_right _ fun r hr => ih r.1 (by simpa using hp.2 r.1) (hi x u hu r hr)).trans
      (Prog.Same.sample_bind _ _ fun r : α × σ => pure (r.1, φ r.2)).symm
/-- Two hosts, one below the other, as one host. -/
def paired (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (x : Q') → τ → Prog O RO (R' x × τ)) (x : Q) (u : σ × τ) : Prog O RO (R x × σ × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2
theorem serve_paired (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : (x : Q') → τ → Prog O RO (R' x × τ)) (p : Prog Q R α) (s : σ) (t : τ) :
    p.serve (paired g h) (s, t) = (fun r => (r.1.1, r.1.2, r.2)) <$> (p.serve g s).serve h t := by
  rw [serve_serve_pair, Functor.map_map]; exact (id_map _).symm
theorem closed_same (q : Closed α) : (q.via fun e => e.elim : Prog O RO α).Same (sample (fixed (fun _ => ()) q)) := by
  rw [← bind_pure (sample _)]
  induction q with
  | ret a => exact (Prog.Same.sample_pure a pure).symm
  | draw l f ih => exact (Prog.Same.right (sample l) ih).trans (Prog.Same.sample_bind l _ pure).symm
  | ask x => exact x.elim
theorem draws_same (p : Moulin.Engine.M α) : (Moulin.Engine.draws p : Prog O RO α).Same (sample (fixed (fun _ => ()) (Moulin.Engine.draws p : Closed α))) := by
  refine .trans (.of_eq ?_) (closed_same _)
  unfold Moulin.Engine.draws
  rw [via_via]
  exact congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)
/-- A program whose private oracles are none. -/
def strip : (x : Q ⊕ Empty) → Prog Q R (Two R Nothing x) | .inl x => call x | .inr e => e.elim
theorem aside_strip (ν : (z : Empty) → PMF (Nothing z)) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) : aside ν p = p.via strip := by
  rw [aside, show Common.keeps ν = fun x T => (·, T) <$> strip (R := R) x from funext₂ fun x T => by rcases x with x | x; exacts [rfl, x.elim], serve_still, Functor.map_map]
  exact id_map _
theorem chance_eq {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} {q : Prog Z V Bool} (h : q.Same ((decide ·) <$> p)) :
    (lazy ν q (fun _ => none) true).toReal = (Env.random ν).Pr p := by
  refine congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe (h.lazy_eq ν fun _ => none)) true).trans ?_)
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  exact if_pos (by simp)
end

/-! ## Draws under two faces -/
section
variable {G : Setup} {F F' : Face G} {α β ι : Type}
inductive Twin : Mid F α → Mid F' α → Prop
  | ret (a) : Twin (.ret a) (.ret a)
  | coin {n k k'} : (∀ i, Twin (k i) (k' i)) → Twin (.coin n k) (.coin n k')
  | draw {e l k k'} : (∀ z, Twin (k z) (k' z)) → Twin (.ask (.draw e l) k) (.ask (.draw e l) k')
theorem Twin.bind {p : Mid F α} {p' : Mid F' α} {f : α → Mid F β} {f' : α → Mid F' β} (h : Twin p p') (hf : ∀ a, Twin (f a) (f' a)) : Twin (p >>= f) (p' >>= f') := by
  induction h with
  | ret a => exact hf a
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
theorem Twin.each {n : ℕ} {p : Fin n → Mid F α} {p' : Fin n → Mid F' α} (h : ∀ i, Twin (p i) (p' i)) : Twin (each n p) (each n p') := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret _
theorem Twin.family [Fintype ι] {p : ι → Mid F α} {p' : ι → Mid F' α} (h : ∀ i, Twin (p i) (p' i)) : Twin (Moulin.Engine.family p) (Moulin.Engine.family p') :=
  (Twin.each fun _ => h _).bind fun _ => .ret _
theorem Twin.elt {d} {p : Mid F ℤ} {p' : Mid F' ℤ} (h : Twin p p') : Twin (Moulin.Engine.elt d p) (Moulin.Engine.elt d p') := (Twin.each fun _ => h).bind fun _ => .ret _
theorem Twin.under (N) : Twin (F := F) (F' := F') (Moulin.Engine.below N) (Moulin.Engine.below N) := .coin fun _ => .ret _
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Moulin.Engine.below in
theorem twin_plant : Twin (F := F) (F' := F') (α := Crs G × Moulin.Engine.Trapdoor G) (do pure (← Moulin.Engine.crs, ← Moulin.Engine.trapdoor)) (do pure (← Moulin.Engine.crs, ← Moulin.Engine.trapdoor)) := by
  have g : Twin (F := F) (F' := F') (Moulin.Engine.family fun _ : Fin 6 => Moulin.Engine.elt 16 (Coin.call (Top.draw true (.around 3.2 0))))
      (Moulin.Engine.family fun _ : Fin 6 => Moulin.Engine.elt 16 (Coin.call (Top.draw true (.around 3.2 0)))) := .family fun _ => .elt (.draw fun _ => .ret _)
  refine .bind ?_ fun _ => .bind ?_ fun _ => .ret _
  · unfold Moulin.Engine.crs
    repeat' first | exact .ret _ | refine Twin.bind ?_ fun _ => ?_ | refine .family fun _ => ?_ | exact .elt (.under _)
  · unfold Moulin.Engine.trapdoor
    exact .family fun _ => .family fun _ => g.bind fun _ => g.bind fun _ => .ret _
theorem Twin.same {O σ : Type} {RO : O → Type} {k : (y : Top F) → σ → Prog O RO (y.Reply F × σ)} {h : (y : Top F') → Unit → PMF (y.Reply F' × Unit)}
    (hk : ∀ e d u, (k (.draw e d) u).Same ((·, u) <$> sample (d.pmf e))) (hh : ∀ e d u, h (.draw e d) u = (d.pmf e).map (·, u)) {p : Mid F α} {p' : Mid F' α} (t : Twin p p') (u : σ) :
    ((ofCoins p).serve k u).Same ((fun r => (r.1, u)) <$> sample (lawWith h (ofCoins p') ())) := by
  induction t with
  | ret a => exact sure (a, ()) fun r => (r.1, u)
  | coin _ ih => exact (Prog.Same.right (sample _) ih).trans (Prog.Same.sample_bind _ _ fun r : α × Unit => pure (r.1, u)).symm
  | @draw e l f f' _ ih =>
    refine .trans (.of_eq (show _ = k (.draw e l) u >>= fun r => (ofCoins (f r.1)).serve k r.2 from rfl)) (((hk e l u).left _).trans ?_)
    rw [bind_map_left, show lawWith h (ofCoins (.ask (.draw e l) f')) () = (h (.draw e l) ()).bind fun r => lawWith h (ofCoins (f' r.1)) r.2 from rfl, hh, PMF.bind_map]
    exact (Prog.Same.right (sample _) ih).trans (Prog.Same.sample_bind _ _ fun r : α × Unit => pure (r.1, u)).symm
end

/-! ## The calls of `couple` -/
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {E : Type} {r : ℕ} {s : Crs (setup Γ C)}
theorem couple_calls {c : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ → Bool} {k : ℕ} (act : ∀ x, (∀ c, x ≠ .pass c) → c (.inl (.inl x)) = false)
    (one : ∀ y, (∀ id u, y ≠ .inr (.finish id u)) → (c y).toNat ≤ k) (x z) : Law.Calls c (couple r s x z) (3 * k) := by
  rcases x with x | y
  · let d : Act (setup Γ C) ⊕ Seat Γ C → Bool | .inl (.pass _) | .inr _ => true | _ => false
    have carry : Law.Calls d (x.carry s z.1) 1 := by
      cases x with
      | crs => trivial
      | start | coin | pass => exact Law.calls_map.2 (Hop.calls_one _)
      | reply c x held =>
        refine ⟨Nat.zero_le _, fun l => ?_⟩
        show Law.Calls d (Option.elim _ _ _) 1
        cases l[c]? with
        | none => trivial
        | some a => exact Hop.calls_ite trivial (Law.calls_map.2 (Hop.calls_one _))
      | seat id c =>
        refine ⟨Nat.zero_le _, fun l => ?_⟩
        show Law.Calls d (Option.elim _ _ _) 1
        cases l[c]? with
        | none => trivial
        | some a => exact Hop.calls_ite (Law.calls_map.2 (Hop.calls_one _)) trivial
    refine Law.calls_map.2 (mul_one (3 * k) ▸ Hop.calls_via carry fun y => ?_)
    rcases y with y | y
    · refine Hop.calls_call _ ?_
      cases y with
      | pass => exact (one _ fun _ _ e => by cases e).trans (by simp only [d, Bool.toNat_true]; omega)
      | _ => rw [act _ fun _ e => by cases e]; exact Nat.zero_le _
    · refine Hop.calls_le (n := k) (m := k + k) ?_ (fun _ => Hop.calls_add (Hop.calls_call _ (one _ fun _ _ e => by cases e)) fun _ => Hop.calls_call _ (one _ fun _ _ e => by cases e))
        (by simp only [d, Bool.toNat_true]; omega)
      cases (Moulin.Engine.honest y.2.2.2.old).head?
      exacts [trivial, Hop.calls_call _ (one _ fun _ _ e => by cases e)]
  · refine Hop.calls_le (n := k) (m := 0) (Hop.calls_call _ (one _ fun _ _ e => by cases e)) (fun seen => ?_) (by omega)
    have fold (n G) (q : List (Run Γ)) : ∀ kept, Law.Calls c (q.foldlM (fun kept x => do
        let m : Moulin.Engine.Seen _ ← call (R := Both Γ C) (.inl (.inl (feed n x)))
        pure (if x matches .open .. then m.map (linksIn ·.1.vals G) else kept)) kept) 0 := by
      induction q with
      | nil => exact fun _ => trivial
      | cons x q ih => exact fun _ => Hop.calls_add (n := 0) (m := 0) (Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ (by rw [act _ fun _ e => by cases e]; rfl)) fun _ => trivial) ih
    generalize (do pure (← seen, ← z.1.seat y) : Option _) = o
    cases o
    exacts [trivial, Hop.calls_add (n := 0) (m := 0) (fold ..) fun _ => trivial]
def finishes : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ → Bool | .inr (.finish ..) => true | _ => false
theorem couple_never (x z) : Law.Calls finishes (couple r s x z) 0 :=
  couple_calls (k := 0) (fun _ _ => rfl) (fun y h => by rcases y with _ | y; exacts [le_rfl, by cases y <;> first | exact le_rfl | exact absurd rfl (h _ _)]) x z
variable {μ : Mode (bare (setup Γ C))} {pass hint}
theorem beneath_sane (x) (u : World (setup Γ C) × E × Pools Γ) (h : u.1.Sane (rules r)) : ∀ y ∈ (beneath r s μ pass hint x u).support, y.2.1.Sane (rules r) := by
  intro y hy
  rcases x with (x | x) | x
  · exact h.moves (moves_acted hy)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact h
theorem joint_sane (x z) {w} (l : E × Pools Γ) (h : w.Sane (rules r)) : ∀ y ∈ (joint r s μ pass hint x z w l).support, y.2.2.1.Sane (rules r) := fun y hy =>
  lawWith_inv (Inv := fun u : World (setup Γ C) × E × Pools Γ => u.1.Sane (rules r)) beneath_sane (couple r s x z) (s := (w, l)) h ((y.1, y.2.1), y.2.2)
    (by rw [law_couple]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)
/-- `couple` beside a host that draws as `beneath` does. -/
theorem couple_hosted {O Y : Type} {RO : O → Type} {k : (q : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ) → Y → Prog O RO (Both Γ C q × Y)} (φ : World (setup Γ C) × E × Pools Γ → Y)
    (e : ∀ q u, finishes q = false → u.1.Sane (rules r) → (k q (φ u)).Same ((fun y => (y.1, φ y.2)) <$> sample (beneath r s μ pass hint q u))) (x z) {w} (l) (h : w.Sane (rules r)) :
    ((couple r s x z).serve k (φ (w, l))).Same ((fun y => ((y.1, y.2.1), φ y.2.2)) <$> sample (joint r s μ pass hint x z w l)) := by
  refine (serve_law_on φ e beneath_sane (couple_never x z) h).trans ?_
  rw [law_couple]
  exact (mapped _ (fun y : _ × _ × _ => ((y.1, y.2.1), y.2.2)) fun y => (y.1, φ y.2)).symm

end Glaze.Game.Joined.OnEngine
