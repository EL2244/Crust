import MoulinUnaided.Proof.Box.NatBatch
import MoulinUnaided.Proof.Names.Make
import MoulinUnaided.Proof.Names.Share
open _root_.Common Moulin.Engine MoulinUnaided.Join
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Join Shared.Games
open Moulin.Engine (Form one)
variable {G : Box.Setup} {S S' ι : Type}

attribute [local irreducible] Form.on Layout.listed unlisted
variable (sh : Lab → Moulin.Fp) (f : Layout.Out → S) (φ : S → S')
theorem entryFrom_map : (entryFrom sh f).map φ = entryFrom sh (φ ∘ f) := by
  simp only [Loading.map, entryFrom, Loading.mk.injEq]
  exact ⟨funext fun p => by rcases p with _ | _ | _ <;> rfl, rfl⟩
theorem moveFrom_map : (moveFrom sh f).map φ = moveFrom sh (φ ∘ f) := rfl
theorem teeFrom_map : (teeFrom sh f).map φ = teeFrom sh (φ ∘ f) := rfl
theorem batchFrom_map (nb : ℕ) : (batchFrom sh f nb).map φ = batchFrom sh (φ ∘ f) nb := by
  simp only [Batch.map, batchFrom, entryFrom_map, Batch.mk.injEq, true_and]
  funext i
  split_ifs
  · rw [Option.map_map]; rfl
  · rfl

theorem batchOnEngine : BatchOnEngine := by
  intro G place a u out P home no K h hk
  have e1 : kindOf a.t = .batch (K / 4) := by rw [kindOf, hk]
  have e2 : homeOf a.t = home := by rw [homeOf, hk]
  have e3 : a.t.to = none := by rw [Task.to, hk]
  obtain rfl : a.t.old = P := by rw [Task.old, hk]
  have hP := h.placing
  have hL := h.layout
  rw [layoutOf] at hL
  obtain ⟨V, v1, v2, v3, v4, -, rfl, -, v8⟩ := view_of hP hL h.ok
  generalize place (kindOf a.t) = P at *
  rw [script_eq u v1 v2 v3 (t := .batching V (K / 4)) (by rw [Trail.of, v1, e1])]
  rw [e2] at hL v2
  have keeps (ω : Join.ModP) : ω ∈ Aux (cellStates P (others a)) V ∩ Tr (cellStates P (others a)) V (Open V) ↔ a.Agrees u (put u ω) :=
    (v8 ω).trans ⟨fun h => ⟨h.1, h.2, by rw [e3]; exact nofun⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [← v1] at hP hL
  obtain ⟨t, b₀, o₀, -, law⟩ := (plays_batching subset_rfl v4 (v1.trans e1) _ subset_rfl).script (mem_sdiff.1 h.ok.2.2.2.1).1
    (shares P V.k a u) (total_shares u hP hL h.ok) (shares_off P V.k a u) (fun ω => image_batching (shares_one P V.k a u ω) _ _)
    (image_batching parts_one _ _) (image_batching (value_one _) _ _) (fun ω => image_batching (φ_one _ ω) _ _)
    (takes_batching _ _) (even P hP _ V rfl) ((keeps (u.1, u.2.1)).2 h.keeps)
  rw [v2] at t o₀ law
  refine ⟨b₀, o₀, t, ?_⟩
  have := congrArg (PMF.map fun (b : Batch (Parts a.t.old)) j => b.map (part _ (some j)))
    (law (fun _ => True) _ trivial (fun _ h => h) fun _ _ h _ => iff_true_intro h)
  simp only [and_true, keeps, PMF.map_comp] at this
  rw [Script.again, Join.again, PMF.map_comp, PMF.map_comp]
  refine Eq.trans (congrArg (PMF.map · _) (funext fun x => funext fun j => ?_)) (this.trans
    (congrArg (PMF.map · _) (funext fun ω => funext fun j => ?_)))
  · exact (Batch.map_map (parts a.t.old) (part _ (some j)) _).symm
  · simp only [comp_apply, batchFrom_map, batchOf, entry_eq u V ω j]

def holdsOf {P : Finset (Box.Party G)} (d : Box.Dealt G (Parts P)) (off : Box.Party G → Box.Place → Moulin.Fp) : Box.Points G :=
  fun o p => total P (d.point o p) + o.elim 0 (off · p)
theorem keying_uses {k : Layout.Kind} (hk : k.Deals) (p : Box.Place) : (k.base p).Uses k := by
  rcases hk with rfl | rfl
  · exact .inl rfl
  · rcases p with (x | l | x) | l
    exacts [show Kind.reshare ≠ .keygen from nofun, first_uses (r := .tag) trivial l, .inr (.inl ⟨x, rfl⟩), .inr (.inr ⟨rfl, l, rfl⟩)]
theorem said_eq (g : CoinE) (v : Moulin.Engine.Dealt) : Box.said (upCoin g) (upPlaces v.1) = Moulin.Engine.said g v :=
  funext fun l => congrArg (v.1 (.inr l) + ·) (spotNo_bij.sum_comp fun i => g l i * v.1 (.inl i))
variable {P : Placing} {a : Account (eng G)} (u : Secrets) {r : Moulin.Proof.Row} {ρ : ℕ} {V : View}
theorem dealt_part (hG : G.Ok) (hk : V.k.Deals) (hL : a.L = P.layout V.k r (some ρ)) (ht : a.t.to = some ρ) (ω : Join.ModP) (o i) (p : Box.Place) :
    part _ o (shares P V.k a u ω ((dealt G (G.t ρ) V).point i p)) = (a.dealt (put u ω) o i).1 (p.map spotNo id) := by
  have h128 := hG.small ρ
  have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [spotAt_no]
  simp only [dealt, map_add, map_sum, map_smul, Account.dealt, ht, Option.elim_some, smul_eq_mul]
  refine congrArg₂ _ ?_ ?_
  · rw [shares, View.base, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, looseL, lift_atom, add_zero, Placing.form,
      lift_atom, base, hL]
    simp only [if_pos (keying_uses hk p), Placing.layout, e]
    rw [name_eq]
    cases o with
    | none => rw [part_none, holding_name]
    | some j => rw [part_parts, share_apply, holding_name, constant_name, show (one _).2 = 0 from rfl, ite_self, add_zero]
  · rw [sum_range]
    refine sum_congr rfl fun x _ => congrArg₂ _ (by cases i <;> rfl) ?_
    have hx : x.val < 127 := by omega
    rw [shares, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, looseL, lift_atom, Placing.form, lift_atom,
      map_zero, map_zero, zero_add, Moulin.Engine.nth, dif_pos hx, show Fin.ofNat 127 x.val = ⟨x, hx⟩ from Fin.ext (Nat.mod_eq_of_lt hx)]
    rfl
theorem dealt_two {E : Moulin.Engine.Setup} (a : Account E) (u : Secrets) (o i) : (a.dealt u o i).2 = a.t.to.elim 0 fun ρ l =>
    ((a.loose u o).2.2 l : Fq) + ∑ e ∈ range (E.t ρ - 1),
      i.elim 0 nodeq ^ (e + 1) * Moulin.Engine.nth (a.loose u o).2.1 e l := by
  unfold Account.dealt
  generalize a.name u = f
  cases a.t.to <;> rfl
theorem dealt_snd (ω : Join.ModP) (i) : (a.dealt (put u ω) (some a.h) i).2 = (a.dealt u (some a.h) i).2 := by
  have e : (a.loose (put u ω) (some a.h)).2 = (a.loose u (some a.h)).2 := by rw [Account.loose, Account.loose, if_pos rfl, if_pos rfl, put]
  rw [dealt_two, dealt_two, e]
theorem madeOf_two (e : Entered G) (j) : (madeOf e).2 j =
    (moveFrom (unlisted e.told) (unlisted (e.shares j)), teeFrom (unlisted e.told) (unlisted (e.shares j))) := rfl
theorem handOf_two (e : Entered G) (j) : (reshareOf e).2 j =
    (entryFrom (unlisted e.told) (unlisted (e.shares j)), moveFrom (unlisted e.told) (unlisted (e.shares j))) := rfl
theorem points_some (u : Secrets) (out j) : upPoints (a.points u) (some j) = upPlaces ((a.entry u out).given j).1 := by
  rw [show (a.entry u out).given = a.holds u from rfl, upPoints, show a.points u (some j) = a.holds u j from rfl]
theorem holds_eq (hG : G.Ok) (hk : V.k.Deals) (hL : a.L = P.layout V.k r (some ρ)) (ht : a.t.to = some ρ) (ω : Join.ModP) :
    holdsOf ((dealt G (G.t ρ) V).map (shares P V.k a u ω)) (fun j => upPlaces (a.off j).1) = upPoints (a.points (put u ω)) := by
  funext i p
  have e : total _ (shares P V.k a u ω ((dealt G (G.t ρ) V).point i p)) =
      (∑ o ∈ insert none (a.t.old.image some), a.dealt (put u ω) o i).1 (p.map spotNo id) := by
    rw [sum_insert (by simp), sum_image fun _ _ _ _ h => Option.some.inj h, total, LinearMap.add_apply, LinearMap.sum_apply,
      add_comm, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
    simp only [dealt_part u hG hk hL ht]
  rw [holdsOf, Dealt.map, e]
  cases i with
  | none => exact add_zero _
  | some j => rfl
theorem keying (hG : G.Ok) (hP : P.Ok V.k) (hk : V.k.Deals) (hL : a.L = P.layout V.k r (some ρ)) (ht : a.t.to = some ρ)
    {out : Results} (ha : a.Ok out) (hu : a.Agrees u u) (rid) (hv : ∀ ω : Join.ModP, ω ∈ Aux (cellStates P (others a)) V ∩
      Tr (cellStates P (others a)) V (Open V) ↔ (∀ p c, a.L.Shown a.t p c → a.cells p c = a.L.exact ω.1 (.inr (p, c))) ∧
        ∀ y ∈ a.seen, y.2 = y.1.on (a.L.exact ω.1) + y.1.2)
    {β₀ β β₁ β' : Type} {c₀ : Program Lin β₀} {c : Program (Box.Sh G) β} {c₁ : Program (Parts (G := G) a.t.old) β₁} {c' : Program Moulin.Fp β'}
    {ψ : Join.ModP → β₀ → β₁} {χ : β → β₁} {χ' : β → β'} {χ₀ : Join.ModP → β₀ → β'} (i₁ : ∀ ω, Program.Image (shares P V.k a u ω) (ψ ω) c₀ c₁)
    (i₂ : Program.Image (parts _) χ c c₁) (i₃ : Program.Image (value a.t.old) χ' c c')
    (i₄ : ∀ ω, Program.Image ((cellStates P (others a)).φ V.k ω) (χ₀ ω) c₀ c') (hf : c₀.Takes (2 ^ 24)) {o : β₀} {l}
    (hp : Plays (cellStates P (others a)) V (Aux (cellStates P (others a)) V) c₀ {x | Free V.k x} (Open V) o l)
    (deal : β → Box.Dealt G (Box.Sh G)) (deal₁ : β₁ → Box.Dealt G (Parts (G := G) a.t.old)) (hd : ∀ b, deal₁ (χ b) = (deal b).map (parts _))
    (hd' : ∀ ω, deal₁ (ψ ω o) = (dealt G (G.t ρ) V).map (shares P V.k a u ω)) :
    let x : Script G := ⟨fun o k => part _ o (shares P V.k a u (u.1, u.2.1) (l.took.getD k 0)), (l.shown.getD · 0)⟩
    ∃ b, x.out c = some b ∧ (named a u ρ rid x).Fits a.t.old c deal x ∧ (deal b).Y = (fun l => V.sh (.Y l)) ∧
      (deal b).holds a.t.old (named a u ρ rid x).off = upPoints (a.points u) ∧
      ((named a u ρ rid x).again a.t.old a.h c deal b).map χ =
        (pick (fun ω => a.Agrees u (put u ω)) (u.1, u.2.1)).map fun ω => ψ ω o := by
  intro x
  have hh : a.h ∈ a.t.old := (mem_sdiff.1 ha.2.2.2.1).1
  let off (j : Box.Party G) : Box.Place → Moulin.Fp := upPlaces (a.off j).1
  have hold (b : β) : (deal b).holds a.t.old off = holdsOf (deal₁ (χ b)) off := by
    funext i p; rw [hd, holdsOf, Dealt.map, total_parts hh]; rfl
  let extra (b : β₁) : Prop := Box.Says ρ (upCoin a.last.g) (holdsOf (deal₁ b) off) a.last.y ∧ ∀ i ∈ G.on ρ ∩ G.C, ∀ p,
    part _ (some a.h) ((deal₁ b).point (some i) p) = part _ (some a.h) ((deal₁ (ψ (u.1, u.2.1) o)).point (some i) p)
  have ext (ω : Join.ModP) : extra (ψ ω o) ↔ ∀ ρ ∈ a.t.to, Moulin.Engine.Says ρ a.last.g (a.holds (put u ω)) a.last.y ∧
      ∀ c ∈ G.on ρ ∩ G.C, a.dealt (put u ω) (some a.h) (some c) = a.dealt u (some a.h) (some c) := by
    have h1 : holdsOf (deal₁ (ψ ω o)) off = upPoints (a.points (put u ω)) := by rw [hd']; exact holds_eq u hG hk hL ht ω
    have h2 (ω i p) : part _ (some a.h) ((deal₁ (ψ ω o)).point i p) = (a.dealt (put u ω) (some a.h) i).1 (p.map spotNo id) := by
      rw [hd']; exact dealt_part u hG hk hL ht ω _ i p
    simp only [extra, h1, h2, ht, Option.mem_def, Option.some.injEq, forall_eq']
    refine and_congr (forall₂_congr fun i _ => by
      rw [points_some _ out, said_eq, show (a.entry _ out).given = a.holds _ from rfl]) (forall₂_congr fun i _ => ⟨fun h => Prod.ext (funext fun p => ?_) ?_,
      fun h p => congrFun (congrArg Prod.fst h) _⟩)
    · obtain ⟨p, rfl⟩ := (spotNo_bij.2.sumMap surjective_id) p
      exact h p
    · exact dealt_snd u ω _
  have keeps (ω : Join.ModP) : (ω ∈ Aux (cellStates P (others a)) V ∩ Tr (cellStates P (others a)) V (Open V) ∧ extra (ψ ω o)) ↔
      a.Agrees u (put u ω) := by rw [hv, ext, and_assoc]; rfl
  have k₀ := (keeps (u.1, u.2.1)).2 hu
  obtain ⟨t, b₀, o₀, e₀, law⟩ := (hp _ subset_rfl).script hh (shares P V.k a u) (total_shares u hP hL ha) (shares_off P V.k a u)
    i₁ i₂ i₃ i₄ hf (even P hP _ V rfl) k₀.1
  change x.True _ _ at t
  change x.out _ = _ at o₀
  change ∀ _ _, _ → _ → _ → ((x.redraw _ _).map _).map _ = _ at law
  clear_value x
  have y₀ : (deal b₀).Y = fun l => V.sh (.Y l) := by have := congrArg Dealt.Y (hd b₀); rw [e₀, hd'] at this; exact this.symm
  refine ⟨b₀, o₀, ⟨t, b₀, o₀, by rw [show (named a u ρ rid x).off = off from rfl, hold, e₀]; exact k₀.2.1⟩, y₀,
    by rw [show (named a u ρ rid x).off = off from rfl, hold, e₀, hd', holds_eq u hG hk hL ht]; rfl, ?_⟩
  rw [← funext fun ω => propext (keeps ω)]
  refine law extra _ k₀.2 (fun _ h => h.1.1) fun x' b t' o' => ?_
  simp only [Named.Fits, t', o', Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', true_and, extra, ← e₀, ← hold]
  rw [hd, hd]
  rfl

theorem keygenOnEngine : KeygenOnEngine := by
  intro G place a u out ρ rid h hk
  have e1 : kindOf a.t = .keygen := by rw [kindOf, hk]
  have e2 : homeOf a.t = ρ := by rw [homeOf, hk]
  have e3 : a.t.to = some ρ := by rw [Task.to, hk]
  have e4 : G.on ρ = a.t.old := by rw [Task.old, hk]; rfl
  have hP := h.placing
  have hL := h.layout
  rw [layoutOf, e3] at hL
  obtain ⟨V, v1, v2, v3, v4, v5, rfl, v7, v8⟩ := view_of hP hL h.ok
  generalize place (kindOf a.t) = P at *
  rw [script_eq u v1 v2 v3 (t := .making V (G.t ρ)) (by rw [Trail.of, v1, e1, e2])]
  rw [e2] at hL v2
  replace v3 := v3.1
  rw [← v1] at hP hL
  obtain ⟨b, o, f, y, p, law⟩ := keying u h.setup hP (.inl (v1.trans e1)) hL e3 h.ok h.keeps rid v8
    (fun ω => image_making (shares_one P V.k a u ω) ρ V.g) (image_making parts_one _ _) (image_making (value_one _) _ _)
    (fun ω => image_making (φ_one _ ω) _ _) (takes_making h.setup _ _)
    (plays_making h.setup subset_rfl v4 (v5 (e1 ▸ nofun)) (v1.trans e1) v2) (·.deal) (·.deal) (fun _ => rfl) fun _ => rfl
  rw [v3] at o f law
  unfold Makes
  rw [e4]
  refine ⟨b, o, f, y ▸ v7 ρ rfl, p, ?_⟩
  have := congrArg (PMF.map fun (b : KeygenOut G (Parts a.t.old)) => ((fun j p => holdsOf b.deal (fun j => upPlaces (a.off j).1) (some j)
    (.inl p) + b.Δ p : Box.Party G → Auth Moulin.Fp), fun j => (b.move.map (part _ (some j)), b.tee.map (part _ (some j))))) law
  rw [PMF.map_comp, PMF.map_comp] at this
  rw [Join.again, PMF.map_comp]
  refine Eq.trans ?_ (this.trans (congrArg (PMF.map · _) (funext fun ω => Prod.ext ?_ (funext fun j => ?_))))
  · exact congrArg (PMF.map · _) (funext fun b => Prod.ext (funext₂ fun j p =>
      congrArg (· + _ + _) (total_parts (mem_sdiff.1 h.ok.2.2.2.1).1 _).symm) rfl)
  · simp only [comp_apply, KeygenOut.map, holds_eq u h.setup (.inl (v1.trans e1)) hL e3, madeOf, (entry_eq u V ω a.h).1,
      points_some _ (V.outs P)]
  · rw [comp_apply (g := put u), madeOf_two, (entry_eq u V ω j).1, (entry_eq u V ω j).2, ← moveFrom_map, ← moveFrom_map,
      ← teeFrom_map, ← teeFrom_map]
    generalize moveFrom V.sh V.held = m, teeFrom V.sh V.held = m'
    rfl
theorem reshareOnEngine : ReshareOnEngine := by
  intro G place a u out P home no ρ rid h hk
  have e1 : kindOf a.t = .reshare := by rw [kindOf, hk]
  have e3 : a.t.to = some ρ := by rw [Task.to, hk]
  obtain rfl : a.t.old = P := by rw [Task.old, hk]
  have hP := h.placing
  have hL := h.layout
  rw [layoutOf, e3] at hL
  obtain ⟨V, v1, v2, v3, -, -, rfl, v7, v8⟩ := view_of hP hL h.ok
  generalize place (kindOf a.t) = P at *
  rw [script_eq u v1 v2 v3 (t := .handing V (G.t ρ)) (by rw [Trail.of, v1, e1, homeOf, hk])]
  replace v3 := v3.1
  rw [← v1] at hP hL
  obtain ⟨b, o, f, y, p, law⟩ := keying u h.setup hP (.inr (v1.trans e1)) hL e3 h.ok h.keeps rid v8
    (fun ω => image_handing (shares P V.k a u ω) ρ V.g) (image_handing _ _ _) (image_handing _ _ _)
    (fun ω => image_handing _ _ _) (takes_handing h.setup _ _)
    (plays_handing h.setup subset_rfl (v1.trans e1) ρ) (·.deal) (·.deal) (fun _ => rfl) fun _ => rfl
  rw [v3] at o f law
  refine ⟨b, o, f, y ▸ v7 ρ rfl, p, ?_⟩
  have := congrArg (PMF.map fun (b : ReshareOut G (Parts a.t.old)) => ((fun j p => holdsOf b.deal (fun j => upPlaces (a.off j).1) (some j)
    (.inl p) : Box.Party G → Auth Moulin.Fp), fun j => (b.entry.map (part _ (some j)), b.move.map (part _ (some j))))) law
  rw [PMF.map_comp, PMF.map_comp] at this
  rw [Join.again, PMF.map_comp]
  refine Eq.trans ?_ (this.trans (congrArg (PMF.map · _) (funext fun ω => Prod.ext ?_ (funext fun j => ?_))))
  · exact congrArg (PMF.map · _) (funext fun b => Prod.ext (funext₂ fun j p =>
      congrArg (· + _) (total_parts (mem_sdiff.1 h.ok.2.2.2.1).1 _).symm) (funext fun j => Prod.ext (by cases b; rfl) rfl))
  · simp only [comp_apply, ReshareOut.map, holds_eq u h.setup (.inr (v1.trans e1)) hL e3, reshareOf, points_some _ (V.outs P)]
  · rw [comp_apply (g := put u), handOf_two, (entry_eq u V ω j).1, (entry_eq u V ω j).2, ← entryFrom_map, ← entryFrom_map,
      ← moveFrom_map, ← moveFrom_map]
    generalize moveFrom V.sh V.held = m, entryFrom V.sh V.held = m'
    rfl
end MoulinUnaided.Proof.Names
