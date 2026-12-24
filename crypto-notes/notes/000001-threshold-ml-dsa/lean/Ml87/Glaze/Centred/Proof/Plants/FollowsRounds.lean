import Ml87.Glaze.Centred.Proof.Plants.FollowsOps
-- A copy of `Glaze.Centred.Proof.Plants.FollowsRounds` at the constants of ML-DSA-87.
/-! # The operations that read or change a run -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}
variable {c : Scene π D R R₀} {O : Openings Γ} {P : Fact π D R₀} {l : Left π D} {T₅ T₅' : Tab (Hashes₅ Γ π)} {m : Mach π D R} {v : Seen π D} {t t' : Safe π Γ R₀ × Outer D R}
  {cm sid : Dig} {r : Run π Γ.ρ}

theorem serve_across_still {ι Q Q' σ : Type} [Fintype ι] {V : Q → Type} {V' : Q' → Type} {h : (x : Q) → σ → Prog Q' V' (V x × σ)} {f : ι → Prog Q V α}
    {g : ι → Prog Q' V' α} {s : σ} (e : ∀ l, (f l).serve h s = (·, s) <$> g l) : (across f).serve h s = (·, s) <$> across g := by
  rw [across, serve_map, serve_each_still fun _ => e _, across, Functor.map_map, Functor.map_map]
/-- The secrets of the run change. -/
theorem Scene.At.secrets {st sd} (h : c.At O (c.Cur cm st sd) l T₅ v t) (ne : st ≠ 0) (k : Calm t.1.1 T₅' t') (up : Up t t') (S : Secrets Γ.ρ) :
    c.At O (c.Cur cm st sd) (l.1, (S, l.2.1.2), l.2.2) T₅' { v with secrets := update v.secrets (c.i, cm) S } t' :=
  let f := h.fact.2
  ⟨h.core.at h.fact.1 (by rw [k.1, update_eq_self]) (fun _ a => update_of_ne a ..) up (k.1 ▸ h.core.owner) (fun _ a => a) (h.core.tossed _ (f.stage ▸ ne)) le_rfl
    h.core.once rfl rfl, k.2, h.register, h.signed, h.stored, h.fact.1, update_self .., k.1 ▸ f.holds, k.1 ▸ f.stage,
    fun s e => k.1 ▸ ⟨(f.rooted s e).1, fun j => up _ _ ((f.rooted s e).2 j)⟩⟩
/-- The run changes in the safe. -/
theorem Scene.At.safe (h : c.At O P l T₅ v t) (away : Away c.runs c.i cm) (mem : (c.i, cm) ∈ v.tossed) {s} (sec : t'.1.1.sec = update t.1.1.sec (c.i, cm) s)
    (tie : Tie t.2.2 T₅' t'.1.2) (out : t'.2 = t.2) (le : Le t.1.2 t'.1.2) {ow} (own : ow = t'.1.1.owner) (more : ∀ y, v.owner y ≠ none → ow y ≠ none) {K} {P' : Fact π D R₀}
    (f : P' (K, l.2) { v with owner := ow } t'.1) : c.At O P' (K, l.2) T₅' { v with owner := ow } t' :=
  ⟨h.core.at away sec (fun _ _ => rfl) le own more mem le_rfl h.core.once rfl rfl, out ▸ tie, h.register, h.signed, h.stored, f⟩

/-! ## Round 1 -/
def Fresh (c : Scene π D R R₀) (cm : Dig) : Fact π D R₀ := fun l v t =>
  Away c.runs c.i cm ∧ (t.1.sec (c.i, cm)).stage = 0 ∧ (c.i, cm) ∈ v.tossed ∧ v.secrets (c.i, cm) = l.2.1.1
theorem toss_leads (h : c.At O P l T₅ (seen m) t) : c.Leads (act .toss) l T₅ m t fun cm l T₅ v t => v.twice ∨ c.At O (Fresh c cm) l T₅ v t := .act <| by
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, serve_seq, serve_sample, bind_map_left, map_bind, ora₅, lower, Functor.map_map, acting,
    Nat.reduceLeDiff, if_false]
  refine .draw _ fun x => (pub_both h.calm _).map ?_
  rintro ⟨cm, _⟩ ⟨_, t'⟩ ⟨⟨rfl, -⟩, k, up⟩
  refine ⟨rfl, or_iff_not_imp_left.2 fun a => ?_⟩
  have new : (c.i, cm) ∉ (seen m).tossed := fun e => a (.inr e)
  have away : Away c.runs c.i cm := fun run y e b => new (h.core.tossed _ (b ▸ (h.core.live _ run y e).stage ▸ stageOf_ne _))
  exact ⟨h.core.at away (by rw [k.1, update_eq_self]) (fun _ a => update_of_ne a ..) up (k.1 ▸ h.core.owner) (fun _ a => a) (Set.mem_insert ..) (Set.subset_insert ..) a rfl rfl,
    k.2, h.register, h.signed, h.stored, away, k.1 ▸ not_not.1 fun e => new (h.core.tossed _ e), Set.mem_insert .., update_self ..⟩
theorem deal_leads (h : (seen m).twice ∨ c.At O (Fresh c cm) l T₅ (seen m) t) {count} (lt : count < R₀) (keys) :
    c.Leads (act (.deal cm count keys)) l T₅ m t fun _ => c.At O (c.Cur cm 1 none) := .act <| by
  simp only [acting]
  refine stop_true fun a => ?_
  replace h := h.resolve_left fun e => a ⟨trivial, e⟩
  refine (lift (y := .deal c.i cm count keys) (by simp) ⟨c.honest, h.fact.2.1, lt⟩ (deal_pairs c.z c.u c.honest h.tie lt)).right ?_
  rintro ⟨⟨y, K, _⟩, _⟩ ⟨_, t'⟩ ⟨⟨rfl, rfl, ⟨tie, le⟩, own, s, sec, st, k⟩, out⟩
  have e : t'.1.1.sec (c.i, cm) = s := (congrFun sec _).trans (update_self ..)
  exact ⟨rfl, h.safe h.fact.1 h.fact.2.2.1 sec tie out le (h.core.owner.trans own.symm) (fun _ a => a) ⟨h.fact.1, h.fact.2.2.2, e ▸ k, e ▸ st, nofun⟩⟩

/-! ## Round 2 -/
def Took (c : Scene π D R R₀) (cm : Dig) : Fact π D R₀ := fun l v t => c.Cur cm 2 none l v t ∧ l.1.got = fun j => ((t.1.sec (c.i, cm)).got j).map (cap c.C c.z c.u c.i)
theorem stable_took : Stable (Took c cm) := fun _ _ _ _ _ _ h a b d e f g => ⟨stable_cur _ _ _ _ _ _ _ _ _ h.1 a b d e f g, a ▸ f ▸ h.2⟩
theorem take_leads (h : c.At O (c.Cur cm 1 none) l T₅ (seen m) t) {cms} (own : cms c.i = cm) (parcels) :
    c.Leads (act (.take cm cms parcels)) l T₅ m t fun ok => c.At O fun l v t => ok → Took c cm l v t := .act <| by
  simp only [acting]
  refine (lift (y := .take c.i cm cms parcels) (by simp) ⟨c.honest, h.fact.2.stage, own⟩ (take_pairs c.z c.u c.honest h.tie h.fact.2.holds)).right ?_
  rintro ⟨⟨y, K, _⟩, _⟩ ⟨_, t'⟩ ⟨⟨rfl, rfl, ⟨tie, le⟩, own, s, sec, k⟩, out⟩
  have e : t'.1.1.sec (c.i, cm) = s := (congrFun sec _).trans (update_self ..)
  exact ⟨rfl, h.safe h.fact.1 (h.core.tossed _ (h.fact.2.stage ▸ one_ne_zero)) sec tie out le (h.core.owner.trans own.symm) (fun _ a => a)
    fun ok => ⟨⟨h.fact.1, h.fact.2.secrets, e ▸ (k ok).2.1, e ▸ (k ok).1, nofun⟩, e ▸ (k ok).2.2⟩⟩
theorem greet_leads (h : c.At O (Took c cm) l T₅ (seen m) t) {y : Ora₅ π Γ.ρ} {a} (kept : t.1.2 (.pub y) = some a) : c.Leads (act (.greet cm sid)) l T₅ m t fun _ =>
    c.At O fun l v t => c.Cur cm 3 (some sid) l v t ∧ v.opened sid c.i = none ∧ v.owner (sid, c.i) ≠ none ∧ t.2 (.pub y) = some a := .act <| by
  simp only [acting]
  refine stop_true fun a => ?_
  have free : m.owner (sid, c.i) = none := not_not.1 fun e => a ⟨trivial, e⟩
  have f := h.fact.1.2
  refine (lift (y := .greet c.i cm sid) (by simp) ⟨c.honest, f.stage, h.core.owner ▸ free⟩ (greet_pairs c.z c.u h.tie f.holds h.fact.2)).right ?_
  rintro ⟨⟨y, K, _⟩, _⟩ ⟨_, t'⟩ ⟨⟨rfl, rfl, ⟨tie, le⟩, own, s, sec, st, k, rt⟩, out⟩
  have e : t'.1.1.sec (c.i, cm) = s := (congrFun sec _).trans (update_self ..)
  refine ⟨rfl, h.safe h.fact.1.1 (h.core.tossed _ (f.stage ▸ two_ne_zero)) sec tie out le (ow := update m.owner (sid, c.i) (some cm)) (by rw [own, ← h.core.owner]; rfl)
    (fun y a => ?_) ⟨⟨h.fact.1.1, f.secrets, e ▸ k, e ▸ st, fun _ b => Option.some.inj b ▸ e ▸ rt⟩, ?_, by simp, le _ _ kept⟩⟩
  · by_cases b : y = (sid, c.i)
    · simp [b]
    · rwa [update_of_ne b]
  · exact Option.eq_none_iff_forall_ne_some.2 fun y b => (h.core.opened _ _ y b).2 free
theorem coin_leads (h : c.At O (fun l v t => c.Cur r.cm 3 (some r.sid) l v t ∧ v.opened r.sid c.i = none ∧ v.owner (r.sid, c.i) ≠ none ∧
      t.2 (.pub (.view r.cms)) = some r.sid) l T₅ (seen m) t) :
    c.Leads (act (.coin r)) l T₅ m t (fun _ => c.At ((c.i, r.cms) :: O) (c.Cur r.cm 3 (some r.sid))) fun _ => R < #(full c.C ((c.i, r.cms) :: O)) := .act <| by
  obtain ⟨f, fresh, own, view⟩ := h.fact
  obtain ⟨a, b⟩ := h.core.opens c.honest (c := l.2.1.1.coin) fresh own view
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, serve_pure, map_pure, acting, Nat.reduceLeDiff, if_false, pure_bind,
    show m.secrets (c.i, r.cm) = _ from f.2.secrets]
  refine stop_false (fun e _ => e.2.trans_lt (b e.1).1) fun _ => ?_
  unfold numbering; split
  next e =>
    simp only [Nat.reduceLeDiff, if_false, map_bind, map_pure]
    exact peek_both fun _ => .pure ⟨rfl, (b e.1).2, h.tie, h.register, h.signed, h.stored, f.1, f.2.move rfl rfl (.refl _)⟩
  next => exact .pure ⟨rfl, a, h.tie, h.register, h.signed, h.stored, f.1, f.2.move rfl rfl (.refl _)⟩

/-! ## Rounds 3 to 5 -/
theorem meet_leads (h : c.At O (c.Cur r.cm 3 (some r.sid)) l T₅ (seen m) t) (same) :
    c.Leads (act (.meet r same)) l T₅ m t fun ok => c.At O fun l v t => ok → c.Cur r.cm 4 (some r.sid) l v t := .act <| by
  simp only [acting]
  have f := h.fact.2
  refine (lift (y := .meet c.i r.cm same) (by simp) ⟨c.honest, f.stage⟩ (meet_pairs c.z c.u h.tie f.holds (f.rooted _ rfl))).right ?_
  rintro ⟨⟨y, _⟩, _⟩ ⟨_, t'⟩ ⟨⟨rfl, rfl, ⟨tie, le⟩, own, s, sec, st, k, rt⟩, out⟩
  have e : t'.1.1.sec (c.i, r.cm) = s := (congrFun sec _).trans (update_self ..)
  refine ⟨rfl, ?_⟩
  rw [show seen (m.after c.C (.act c.i c.run (.meet r same)) y) = seen m by simp only [Mach.after]; split <;> rfl]
  exact h.safe h.fact.1 (h.core.tossed _ (f.stage ▸ three_ne_zero)) sec tie out le (h.core.owner.trans own.symm) (fun _ a => a)
    fun ok => ⟨h.fact.1, f.secrets, e ▸ k, e ▸ st ok, fun _ b => Option.some.inj b ▸ e ▸ rt⟩
variable (h : c.At O (c.Cur r.cm 4 (some r.sid)) l T₅ (seen m) t)
include h
theorem kept_pair {T₅ t'} (k : Calm t.1.1 T₅ t') (up : Up t t') (y : Use Γ.ρ) {j} (e : y.group = {c.i, j}) :
    c.Pair (y.read rd (l.1.roots j)) T₅ (fetch c.C c.i r.cm y) t' fun r r' => r.1 = r'.1 ∧ Calm t.1.1 r.2 r'.2 ∧ Up t' r'.2 :=
  let rt := h.fact.2.rooted _ rfl; fetch_kept k c.honest h.fact.2.stage ⟨rt.1, fun j => up _ _ (rt.2 j)⟩ (two_le c) y e
theorem draw_leads (coins) : c.Leads (act (.draw r coins)) l T₅ m t fun _ => c.At O (c.Cur r.cm 4 (some r.sid)) := .act <| by
  have f := h.fact.2
  have sd := (f.rooted _ rfl).1
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, serve_seq, map_bind, acting, Nat.reduceLeDiff, if_false, if_true, Nat.zero_le, pure_bind,
    show m.secrets (c.i, r.cm) = _ from f.secrets]
  rw [serve_across_still (g := fun V : PieceSet Γ.ρ => if c.i ∈ V.1 then pure 0 else
    rd (.root r.sid V.1ᶜ (among (t.1.1.sec (c.i, r.cm)).seeds V.1ᶜ)) >>= fun x => rd (.piece r.salt V x)) fun V => by
      split
      · rfl
      · simp only [serve_seq, ora₅, serve_call, lower, bind_map_left, map_bind]; rw [← f.holds.2]; rfl, bind_map_left]
  refine (Pairs.across (I := Calm t.1.1) Up.refl Up.trans (fun V _ _ k _ => .ite .rfl (fun _ => .pure ⟨rfl, k, .refl _⟩) fun a =>
    fetch_read k c.honest f.stage sd (.piece r.salt V) (mem_compl.2 a) (Keys.card_holders c.sizes V).le) h.calm).bind ?_
  rintro ⟨p, _⟩ ⟨_, t₁⟩ ⟨rfl, k, up⟩
  rw [serve_across_still (g := fun G => if c.i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else (∑ V with Disjoint V.1 G, p V + ·) <$>
    (rd (.root r.sid G (among (t.1.1.sec (c.i, r.cm)).seeds G)) >>= fun x => rd (.noise r.salt G x))) fun G => by
      split
      · rfl
      · simp only [serve_seq, serve_map, ora₅, serve_call, lower, bind_map_left, map_bind, Functor.map_map]; rw [← f.holds.2]; rfl, bind_map_left]
  refine (Pairs.across (I := Calm t.1.1) Up.refl Up.trans (fun G _ _ k _ => .ite .rfl (fun _ => .pure ⟨rfl, k, .refl _⟩) fun a =>
    (fetch_read k c.honest f.stage sd (.noise r.salt G) (not_not.1 fun b => a (.inl b)) ?_).map fun _ _ e => ⟨by rw [e.1], e.2⟩) k).bind ?_
  · have ne : G ≠ ∅ := fun e => a (.inl (e ▸ notMem_empty _))
    have : #G - 1 < Γ.ρ.groups.length := by simpa [Row.noise, ne] using mt Or.inr a
    have := c.sizes.groups c.lt
    show #G ≤ _; omega
  rintro ⟨e, _⟩ ⟨_, t₂⟩ ⟨rfl, k', up'⟩
  exact .pure ⟨rfl, h.secrets four_ne_zero k' (up.trans up') _⟩
theorem commit_leads : c.Leads (act (.commit r)) l T₅ m t fun _ => c.At O (c.Cur r.cm 4 (some r.sid)) := .act <| by
  have f := h.fact.2
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, serve_seq, serve_sample, bind_map_left, map_bind, acting, Nat.reduceLeDiff, if_false, if_true,
    Nat.zero_le, show m.secrets (c.i, r.cm) = _ from f.secrets, forMembers]
  rw [show keyOf 0 c.X m c.i r = l.2.1.1.key from congrArg (·.key) f.secrets]
  refine .draw _ fun ψ => ?_
  rw [serve_each_still (g := fun j => if j ∈ univ.erase c.i then if Γ.ρ.α₀ = none then pure 0 else rd (.mask r.salt {c.i, j} (l.1.roots j)) else pure 0) fun j => by
    split_ifs; exacts [rfl, lower_ora .., rfl], bind_map_left]
  refine (each_both h.calm fun j _ _ k up => .ite .rfl (fun _ => .ite .rfl (fun _ => .pure ⟨rfl, k, .refl _⟩) fun _ => kept_pair h k up (.mask r.salt {c.i, j}) rfl)
    fun _ => .pure ⟨rfl, k, .refl _⟩).bind ?_
  rintro ⟨mask, _⟩ ⟨_, t₁⟩ ⟨rfl, k, up⟩
  refine .draw _ fun x => ?_
  simp only [ora₅, serve_call, lower, Functor.map_map]
  dsimp only [Kept.fill]
  exact (pub_both k (.commit r.sid c.i (_, _, x))).map fun _ _ e => ⟨e.1.1, h.secrets four_ne_zero e.2.1 (up.trans e.2.2) _⟩
theorem agreeing_pair {T₅ t'} (k : Calm t.1.1 T₅ t') (up : Up t t') (out : Bool) (j) :
    c.Pair (rd (.agree r.salt (if out then c.i else j) (if out then j else c.i) (l.1.roots j) (commonSum l.2.1.1.key {c.i, j}))) T₅
      (fetch c.C c.i r.cm (.agree r.salt (if out then c.i else j) (if out then j else c.i) (commonSum (m.secrets (c.i, r.cm)).key {c.i, j}))) t'
      fun r r' => r.1 = r'.1 ∧ Calm t.1.1 r.2 r'.2 ∧ Up t' r'.2 := by
  rw [show m.secrets (c.i, r.cm) = _ from h.fact.2.secrets]
  exact kept_pair h k up (.agree ..) (by cases out <;> simp [Use.group, pair_comm])
theorem agree_leads (j) : c.Leads (act (.agree r j)) l T₅ m t fun _ => c.At O (c.Cur r.cm 4 (some r.sid)) := .act <| by
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, ora₅, lower, Functor.map_map, acting, agreeing, Nat.zero_le, if_true, keyOf]
  exact (agreeing_pair h h.calm (.refl _) true j).map fun _ _ e => ⟨e.1, h.still (stable_cur _ _ _) e.2.1 e.2.2⟩
theorem check_leads (agree) : c.Leads (act (.check r agree)) l T₅ m t fun _ => c.At O (c.Cur r.cm 4 (some r.sid)) := .act <| by
  simp only [Scene.left, actL, coded, serve_map, acting, forMembers]
  rw [others_eq c.z c.u (g := fun j => rd (.agree r.salt (if false then c.i else j) (if false then j else c.i) (l.1.roots j) (commonSum l.2.1.1.key {c.i, j}))) fun j _ => by
      simp only [op₅, serve_call, opL, operate₅, serve_map, ora₅, lower, Functor.map_map]; rfl,
    serve_each_still (g := fun j => if j ∈ univ.erase c.i then fetch c.C c.i r.cm (.agree r.salt (if false then c.i else j) (if false then j else c.i)
      (commonSum (m.secrets (c.i, r.cm)).key {c.i, j})) else pure 0) fun j => by split <;> [exact serve_call ..; rfl]]
  simp only [Functor.map_map]
  exact (each_both h.calm fun j _ _ k up => .ite .rfl (fun _ => agreeing_pair h k up false j) fun _ => .pure ⟨rfl, k, .refl _⟩).map
    fun _ _ e => ⟨by rw [e.1], h.still (stable_cur _ _ _) e.2.1 e.2.2⟩
theorem open_leads : c.Leads (act (.open r)) l T₅ m t fun _ => c.At O (c.Cur r.cm 4 (some r.sid)) := .act <| by
  have e : m.secrets (c.i, r.cm) = _ := h.fact.2.secrets
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, serve_pure, map_pure, acting, fixing, Nat.reduceLeDiff, if_false, if_true, Nat.zero_le]
  split
  · simp only [bind_assoc, pure_bind]
    exact peek_both fun _ => .pure ⟨by rw [← e], h⟩
  · exact .pure ⟨by rw [← e], h⟩
theorem store_leads (lst kid u x) : c.Leads (act (.store r lst kid u x)) l T₅ m t fun _ => c.At O fun _ _ _ => True := .act <| by
  have st : m.stored c.i = l.2.1.2 := (congrFun h.stored _).trans (update_self ..)
  simp only [Scene.left, actL, coded, serve_map, op₅, serve_call, opL, operate₅, serve_seq, map_bind, serve_pure, map_pure, acting, Nat.reduceLeDiff, if_false, if_true,
    Nat.zero_le, pure_bind, keyOf, show m.secrets (c.i, r.cm) = _ from h.fact.2.secrets, st]
  rw [serve_each_still (g := fun j => rd (.pair kid {c.i, j} (l.1.roots j))) fun j => lower_ora .., bind_map_left, ← bind_pure_comp]
  refine (each_both h.calm fun j _ _ k up => kept_pair h k up (.pair kid {c.i, j}) rfl).bind ?_
  rintro ⟨pair, _⟩ ⟨_, t₁⟩ ⟨rfl, k, up⟩
  have := (h.with (P' := fun _ _ _ => True) trivial).still (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) k up
  exact .pure ⟨trivial, this.core.change (fun _ _ _ _ => ⟨rfl, rfl⟩) (.refl _) this.core.owner (fun _ a => a) this.core.tossed this.core.once rfl rfl, this.tie,
    h.register, h.signed, (congrArg (update · c.i _) h.stored).trans (update_idem ..), trivial⟩

end Glaze.Game.Generated.Plants.Follow
