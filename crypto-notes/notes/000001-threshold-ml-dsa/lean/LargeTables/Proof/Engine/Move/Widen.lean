import LargeTables.Proof.Engine.Move.Whole
import LargeTables.Proof.Engine.Move.Reach

/-! # A shift of the blind spreads S over the ideal of D -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests Program SeedEngine
open scoped ENNReal TensorProduct
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {fake : Bool}

def changeW (u : G.Ver) : G.Slotted := fun _ ρ => fun | .blind t => algebraMap _ _ ((G.kind ρ).coords.repr (u ρ) t) | _ => 0
variable (C C' z τ fake) in
def share (x : G.Dg → G.Ver) (t : G.Table) (rid : G.Dg) : G.Table :=
  (closer C τ rid).elim 0 fun a => nudge C C' z rid a.2.L.prog a.1 fake (changeW (x rid)) t
variable (C C' z τ fake) in
def turns (x : G.Dg → G.Ver) (t : G.Table) : G.Table := ∑ rid, share C C' z τ fake x t rid
theorem row_plain (ok : G.Ok) {P : G.Program} (w : G.Slotted) {d : G.Slotted} (h : ∀ s, Aside (d s)) {ρ} (hb : ∀ u, ∃ a : G.V ρ, ∀ s, d s ρ (.blind u) = algebraMap _ _ a)
    (y : G.Row ρ) : P.rowValue (w + d) y = P.rowValue w y := by
  by_cases c : ∃ a i, y = .guard (.blind a) i
  · obtain ⟨a, i, rfl⟩ := c
    by_cases s : P.slice (.blind a : G.Held ρ) = 0
    · simp only [P.rowValue_idle _ (z := .guard (.blind a) i) fun y => by simp [row, s]]
    obtain ⟨b, hb⟩ := hb a
    have pl := (ok.shapes ρ).2
    have := ((pl.2 fun _ => algebraMap _ _ b).2 ⟨_, fun _ => rfl⟩).2 i
    simp only [P.rowValue_guard _ s, Setting.Program.held, pl.1, mem_univ, if_true, Pi.add_apply, hb, Ring.guarded, mul_add, map_add, sum_add_distrib] at this ⊢
    rw [this, add_zero]
  · simp only [rowValue, Pi.add_apply, P.row_aside (h _) _ y fun a i e => absurd ⟨a, i, e⟩ c]
namespace Scene
variable (h : Scene C C' X z τ η)
include h
theorem readyW {rid a} (c : Closer C τ rid a) (x : G.Ver) : Ready C C' X z τ η rid a.2.L.prog a.1 (changeW x) := by
  obtain ⟨p, hp, e, -⟩ := h.last c
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok h.facts hp
  exact ⟨h.given, h.facts, h.kept, ⟨a.1, p, hp, by rw [e]; rfl⟩, ok.honest, fun _ _ => ⟨_, fun _ => rfl⟩, fun _ _ _ => rfl⟩
variable (x : G.Dg → G.Ver) (t : G.Table)
theorem hiddenW : (turns C C' z τ fake x t).Hidden C C' := sum_hidden fun rid => by
  unfold share
  cases e : closer C τ rid with
  | none => exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | some a => exact (h.readyW (closer_spec e) _).hidden
theorem meetsW (rid : G.Dg) : Meets z rid (turns C C' z τ fake x t) (share C C' z τ fake x t rid) := by
  refine sum_meets (fun r r' ne => ?_) (fun r => ?_) rid <;> unfold share <;> cases closer C τ r
  exacts [⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩, shiftOf_apart h.facts ne, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
theorem meetsW_some {rid a} (c : Closer C τ rid a) : Meets z rid (turns C C' z τ fake x t) (nudge C C' z rid a.2.L.prog a.1 fake (changeW (x rid)) t) := by
  simpa only [share, h.closer_eq c, Option.elim_some] using h.meetsW (fake := fake) x t rid
theorem meetsW_none {rid} (c : closer C τ rid = none) : Meets z rid (turns C C' z τ fake x t) 0 := by
  simpa only [share, c, Option.elim_none] using h.meetsW (fake := fake) x t rid
theorem turn_eq {t t' : G.Table} (a : t + turns C C' z τ fake x t = t' + turns C C' z τ fake x t') : turns C C' z τ fake x t = turns C C' z τ fake x t' := by
  refine sum_congr rfl fun rid _ => ?_
  cases e : closer C τ rid with
  | none => simp only [share, e, Option.elim_none]
  | some c =>
    simp only [share, e, Option.elim_some]
    exact (h.readyW (closer_spec e) (x rid)).nudge_eq (h.hiddenW x t) (h.meetsW_some x t (closer_spec e)) (h.hiddenW x t') (h.meetsW_some x t' (closer_spec e)) a
theorem turn_inj : Injective fun ω : Omega G => (ω.1 + turns C C' z τ fake x ω.1, ω.2) := fun ω ω' e => by
  have a : ω.1 + turns C C' z τ fake x ω.1 = ω'.1 + turns C C' z τ fake x ω'.1 := congrArg Prod.fst e
  rw [h.turn_eq x a] at a
  exact Prod.ext (add_right_cancel a) (congrArg Prod.snd e :)
/-- In a snapshot in which all honest parties hold their slices, the shift keeps the fit and moves values off the wires that rows, Y and β read. -/
theorem movedW {rid j p} (hp : z.past rid j = some p) {S : Snap G} (B : S.Before z rid) (full : Tests.Full C S p.L.prog.depth) :
    (p.L.prog.FitsOn Cᶜ (S.points C C' fake (t + turns C C' z τ fake x t)) ↔ p.L.prog.FitsOn Cᶜ (S.points C C' fake t)) ∧
    ∃ d : G.Slotted, (∀ s, Aside (d s)) ∧ (∀ ρ u, ∃ a : G.V ρ, ∀ s, d s ρ (.blind u) = algebraMap _ _ a) ∧
      ∀ s, p.L.prog.Same (S.values C C' fake (t + turns C C' z τ fake x t) s) ((S.values C C' fake t + d) s) := by
  cases e : closer C τ rid with
  | none =>
    have := points_apart (C' := C') (fake := fake) h.facts B (h.meetsW_none (fake := fake) x t e).deal t
    exact ⟨by rw [this], 0, fun _ => .zero, fun _ _ => ⟨0, fun _ => (map_zero _).symm⟩, fun s => by simp only [Snap.values, this, add_zero, Same.refl]⟩
  | some a =>
    have r := h.readyW (closer_spec e) (x rid)
    have sh := r.shifted (h.hiddenW (fake := fake) x t) (h.meetsW_some x t (closer_spec e))
    have pp := r.prog hp
    obtain ⟨_, _, -, -, -, rr⟩ := past_ok h.facts hp
    have sn : z.snap p = z.last rid a.2.L.prog := by rw [← pp, ← rr]; rfl
    have all : ∀ l ∉ C, (z.past rid l).isSome := fun l hl => let ⟨p₁, b, _⟩ := full l hl; let ⟨p₂, b', _⟩ := B l p₁ b; Option.isSome_iff_exists.2 ⟨p₂, b'⟩
    refine ⟨?_, slid a.2.L.prog 0 (drafts C C' z rid a.2.L.prog fake (changeW (x rid)) t), slid_aside, fun _ _ => ⟨_, fun _ => r.slid_blind ..⟩,
      fun s => by rw [values_eq h.given h.facts hp B full, values_eq h.given h.facts hp B full, sn, pp]; exact sh.values all s⟩
    rw [pp]
    refine forall_congr' fun ρ => forall_congr' fun w => forall_congr' fun hw => forall_congr' fun hf => ?_
    have fit : (G.kind ρ).Fits Cᶜ ((a.2.L.prog.held w).deg G.f) fun l => a.2.L.prog.moved (drafts C C' z rid a.2.L.prog fake (changeW (x rid)) t l) 0 ρ w := by
      have z0 : (G.kind ρ).Fits Cᶜ ((a.2.L.prog.held w).deg G.f) fun _ => 0 := (Ring.Has.zero ..).fits
      have wd (hd : a.2.L.prog.Drafted w) := let ⟨g, b, c⟩ := ((sh.words.2 ρ).1 w hd).1
        (⟨g, b, fun l _ => c l (mem_univ _)⟩ : (G.kind ρ).Fits Cᶜ _ _)
      cases w
      case prog => simpa only [(drafts_aside _).prog] using z0
      case seed => simpa only [(drafts_aside _).seed] using z0
      case root => exact z0
      case iota => exact z0
      all_goals exact wd ⟨hw, nofun, nofun⟩
    have eq (l) (hl : l ∈ Cᶜ) : S.points C C' fake (t + turns C C' z τ fake x t) l ρ w = S.points C C' fake t l ρ w +
        a.2.L.prog.moved (drafts C C' z rid a.2.L.prog fake (changeW (x rid)) t l) 0 ρ w := by
      rw [points_eq h.given h.facts hp B full _ _ (mem_compl.1 hl), points_eq h.given h.facts hp B full _ _ (mem_compl.1 hl), sn]
      exact sh.last_points (all l (mem_compl.1 hl)) ρ w (used_of_slice hw)
    obtain ⟨m, fit⟩ := Ring.fits_iff.1 fit
    simp only [Ring.fits_iff]
    exact ⟨fun ⟨_, a⟩ => ⟨_, (a.sub fit).congr (fun l hl => by rw [eq l hl, add_sub_cancel_right]) fun _ => rfl⟩,
      fun ⟨_, a⟩ => ⟨_, (a.add fit).congr (fun l hl => (eq l hl).symm) fun _ => rfl⟩⟩
end Scene
theorem Scene.sound_turn (h : Scene C C' X z τ η) (x) (ω : Omega G) (r) : Sound C C' fake (ω.1 + turns C C' z τ fake x ω.1, r) τ ↔ Sound C C' fake ω τ := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  obtain ⟨q, a⟩ := e
  cases q with
  | send j p S =>
    refine forall_congr' fun c => ?_
    obtain ⟨p', hp', pp, B, full, -⟩ := h.closing he c
    simpa only [Snap.Fits, pp] using (h.movedW x ω.1 hp' B full).1
  | first P S y =>
    obtain ⟨j, p, own, rfl, -, B, -⟩ := h.facts.firsts P S y a he
    obtain ⟨p', hp', -, eq, -⟩ := B j p own
    have pp : p.L.prog = p'.L.prog := by rw [eq]; rfl
    simp only [← and_assoc]
    refine and_congr_left fun all => ?_
    obtain ⟨fit, d, a, b, same⟩ := h.movedW (fake := fake) x ω.1 hp' B fun l hl => by
      obtain ⟨q, hq, k⟩ := all l hl
      have := (levels_eq h.facts hp' B hq).1
      exact ⟨q, hq, by simp only [Live.levels] at *; omega⟩
    rw [pp]
    refine and_congr fit (forall_congr' fun ρ => forall_congr' fun _ => forall_congr' fun row => ?_)
    rw [alike_row (good_of h.given h.facts hp') same, row_plain h.given.ok _ a (b ρ)]
  | _ => rfl

variable (C C' z τ fake) in
def along (t : G.Table) : (G.Dg → G.Ver) →+ G.Dg → G.Ver := AddMonoidHom.mk' (fun r => onClosers C C' z τ fake t fun rid ρ w _ q =>
    r rid ρ * q.L.prog.error w q.L.seen ρ (q.L.prog.blocks ρ).length) fun x y => by
  funext rid ρ
  simp only [onClosers, Pi.add_apply]
  cases closer C τ rid with
  | none => simp
  | some a => simp only [Option.elim_some]; split_ifs <;> simp [add_mul]
variable (C C' z τ fake) in
def across (t : G.Table) : (G.Dg → G.Ver) →+ G.Dg → G.Ver := AddMonoidHom.mk' (fun r => onClosers C C' z τ fake t fun rid ρ w _ q =>
    r rid ρ * gen (q.L.prog.reach w q.L.seen ρ ⊔ q.L.prog.star w q.L.seen q.L.opened ρ)) fun x y => by
  funext rid ρ
  simp only [onClosers, Pi.add_apply]
  cases closer C τ rid with
  | none => simp
  | some a => simp only [Option.elim_some]; split_ifs <;> simp [add_mul]
variable (C C' z τ fake) in
def total (t : G.Table) : G.Dg → G.Ver := onClosers C C' z τ fake t fun _ ρ w _ q => q.L.prog.blindSum w q.L.seen q.L.opened ρ
variable (C C' z τ fake) in
def blinds (t : G.Table) : G.Dg → G.Ver := onClosers C C' z τ fake t fun _ ρ w _ _ => blindValue w ρ
namespace Scene
variable (h : Scene C C' X z τ η)
include h
theorem weight_wide (t : G.Table) (r : G.Dg → G.Ver) : (wide C C' fake).weight (t, r) τ =
    (byHand C C' fake).weight (t, across C C' z τ fake t r - total C C' z τ fake t) τ := by
  refine Peeks.World.weight_congr _ _ _ _ fun e he => congrFun (congrArg _ ?_) _
  obtain ⟨q, a⟩ := e
  cases q with
  | send j p S =>
    simp only [wide, byHand, wideAnswer, wideMessage]
    split_ifs with c
    · obtain ⟨p', hp', pp, B, full, -⟩ := h.closing he c
      have cl := h.closer_eq (a := (j, p)) ⟨S, a, he, rfl, c⟩
      cases (p.as C' fake j).message (S.table C C' t) j <;> try rfl
      simp only [bump, values_eq h.given h.facts hp' B full, snap_last h.facts hp', ← pp]
      congr 2; funext ρ; split_ifs with hρ
      · simp only [Pi.sub_apply, total, across, AddMonoidHom.mk'_apply, onClosers, cl, Option.elim_some, if_pos hρ, widened]
      · rfl
    · rfl
  | _ => rfl
variable (hF : StepFacts) {ω : Omega G} (sound : Sound C C' fake ω τ) (x : G.Dg → G.Ver) (r : G.Dg → G.Ver)
omit sound in
/-- All answers stay but those that complete Blind. -/
theorem stayW {e} (he : e ∈ τ) (plain : ∀ j p S, e.1 = .send j p S → ¬ S.Completes C j p) (r') :
    answer C C' fake false (ω.1 + turns C C' z τ fake x ω.1, r) e.1 = answer C C' fake false (ω.1, r') e.1 := by
  obtain ⟨l, q, own, B, who⟩ := entry_name h.facts he
  cases c : closer C τ q.L.rid with
  | none =>
    rw [answer_apart (ω := (ω.1, r)) h.facts (h.meetsW_none x ω.1 c) fake false rfl own rfl B who]
    cases e.1 <;> rfl
  | some a =>
    have cl := closer_spec c
    refine (h.readyW cl _).answer_stay (h.hiddenW ..) (h.meetsW_some x _ cl) (due_of_test h.reach) he B (fun j p S w => (who j p S w).1) (fun _ _ _ _ _ _ _ _ => rfl)
      (fun p S ex tk => ?_) _ _
    obtain ⟨p', hp', e', -⟩ := h.last cl
    obtain ⟨S', m', he', r', c'⟩ := cl
    obtain ⟨o, rr⟩ := who a.1 p S (by rw [ex]; rfl)
    rw [ex] at B
    obtain ⟨i, hi, x₁⟩ := List.getElem_of_mem he
    obtain ⟨i', hi', x₂⟩ := List.getElem_of_mem he'
    have := h.facts.once ⟨i, hi⟩ ⟨i', hi'⟩ a.1 p S a.2 S' (rr.trans r'.symm) (by rw [tk, e', (levels_eq h.facts hp' B o).1]; rfl)
      (.inl ⟨by simp only [Fin.getElem_fin, x₁, ex], by simp only [Fin.getElem_fin, x₂]⟩)
    cases this
    exact plain _ _ _ (by rw [← x₁, x₂]) c'
include hF sound
/-- At a message that completes Blind: the values after the shift, and the message. -/
theorem turned (ans : Answered C C' fake ω τ) {j p S a} (he : ⟨.send j p S, a⟩ ∈ τ) (c : S.Completes C j p) :
    let w := (z.last p.L.rid p.L.prog).values C C' fake ω.1; let w' := S.values C C' fake (ω.1 + turns C C' z τ fake x ω.1); let n ρ := (p.L.prog.blocks ρ).length
    S.values C C' fake ω.1 = w ∧ (∀ ρ ∈ p.L.prog.rings, p.L.prog.reach w' p.L.seen ρ = p.L.prog.reach w p.L.seen ρ ∧
      p.L.prog.error w' p.L.seen ρ (n ρ) = p.L.prog.error w p.L.seen ρ (n ρ) ∧ p.L.prog.star w' p.L.seen p.L.opened ρ = p.L.prog.star w p.L.seen p.L.opened ρ ∧
      blindValue w' ρ = blindValue w ρ + x p.L.rid ρ) ∧ ∃ m : G.Ver, (p.as C' fake j).message (S.table C C' ω.1) j = .blind m ∧
      (p.as C' fake j).message (S.table C C' (ω.1 + turns C C' z τ fake x ω.1)) j = .blind fun ρ => if ρ ∈ p.L.prog.rings then
        m ρ + (p.L.prog.blindSum w' p.L.seen p.L.opened ρ - p.L.prog.blindSum w p.L.seen p.L.opened ρ) else m ρ := by
  intro w w' n
  have cl : Closer C τ p.L.rid (j, p) := ⟨S, a, he, rfl, c⟩
  obtain ⟨p', hp', e', le, full'⟩ := h.last cl
  obtain ⟨p'', hp'', pp, B, full, -⟩ := h.closing he c
  cases hp'.symm.trans hp''
  have rd := h.readyW cl (x p.L.rid)
  have sh := rd.shifted (h.hiddenW (fake := fake) x ω.1) (h.meetsW_some x ω.1 cl)
  dsimp only at hp' e' rd sh
  have own := (h.facts.peeks _ he j p S rfl).1
  obtain ⟨m, m₁, m₂⟩ := sh.closing hp' (pp ▸ full')
  have all : ∀ l ∉ C, (z.past p.L.rid l).isSome := let ⟨_, a⟩ := full'; fun l hl => let ⟨p₁, b, _⟩ := a l hl; Option.isSome_iff_exists.2 ⟨p₁, b⟩
  have fit : (z.last p.L.rid p'.L.prog).Fits C C' fake ω p'.L.prog := fun ρ w a b => by
    obtain ⟨f, hf, e⟩ := sound _ he c ρ w (pp ▸ a) b
    exact ⟨f, pp ▸ hf, fun l hl => (e l hl).trans (by simp only [points_eq h.given h.facts hp' B full fake ω.1 (mem_compl.1 hl), snap_last h.facts hp'])⟩
  have chk := checked_fit hF h.given h.reach h.good sound ans hp' all fit
  rw [← pp] at chk
  rw [← e'] at m₁ m₂
  have g := rd.good
  have lv : p'.L.levels = p.L.prog.depth + 1 + p.L.prog.height := by simp only [Live.levels, pp]
  have sn : p.L.seen = p'.L.seen.take (p.L.prog.height + 2) := by rw [pp, e', upto_seen, Live.levels, pubs_two]
  have op : p.L.opened = p'.L.opened := by
    rw [e']; simp only [Live.opened, upto_prog, upto_seen, Live.levels, pubs_two, List.getElem?_take, Nat.lt_add_one, if_true]
  have val (t) : S.values C C' fake t = (z.last p.L.rid p.L.prog).values C C' fake t := by rw [values_eq h.given h.facts hp' B full, snap_last h.facts hp', ← pp]
  set d := slid p.L.prog 0 (drafts C C' z p.L.rid p.L.prog fake (changeW (x p.L.rid)) ω.1) with hd
  have same (s) : p.L.prog.Same (w' s) ((w + d) s) := by simp only [w', val]; exact sh.values all s
  have vw {ρ} (hρ : ρ ∈ p.L.prog.rings) (u) := reach_views (P := p.L.prog) (ρ := ρ) (v := p.L.seen) (v' := p'.L.seen)
    (fun m hm => by rw [sn]; exact List.getElem?_take_of_lt (by have := length_le_height hρ; omega)) u
  refine ⟨val _, fun ρ hρ => ?_, m, by rw [rd.table_last B own, m₁], ?_⟩
  · have hl := length_le_height hρ
    have rows (y : G.Row ρ) : p.L.prog.rowValue (w + d) y = p.L.prog.rowValue w y := row_plain h.given.ok w slid_aside (fun _ => ⟨_, fun _ => rd.slid_blind ..⟩) y
    have lev (i) (hi : i < (p.L.prog.blocks ρ).length) (u : Fin 14) (hu : u.val < 2 * (p.L.prog.blocks ρ).getD i 0 - 2) :
        p.L.prog.trueLevel (w + d) p'.L.seen ρ i u = p.L.prog.trueLevel w p'.L.seen ρ i u := by
      refine sh.level hp' (by omega) ?_ chk hρ hu
      obtain ⟨g, a⟩ := full'
      obtain ⟨_, _, -, -, ok, -⟩ := past_ok h.facts hp'
      obtain ⟨q₀, b₀, -, d₀⟩ := a j ok.honest
      cases hp'.symm.trans b₀
      refine ⟨p'.digest (i + 1), fun l hl => ?_⟩
      obtain ⟨q, b, k, d⟩ := a l hl
      exact ⟨q, b, by omega, ((same_view h.facts hp' b le k (pubs_two _).ge (h.facts.one _ _ _ _ _ hp' b) (d.trans d₀.symm)).2 _ (by rw [← pp]; omega)).symm⟩
    obtain ⟨-, -, hb, laid, -⟩ := g.checks ρ hρ
    have bv : blindValue (w + d) ρ = blindValue w ρ + x p.L.rid ρ := by
      simp only [blindValue, dif_pos (exists_lane ρ), Pi.add_apply, hd, rd.slid_blind, changeW, map_add, Ring.out_algebraMap, add_smul, sum_add_distrib,
        (G.kind ρ).coords.sum_repr]
    have ga : gamma (w + d) ρ = gamma w ρ := funext fun s => by
      simp only [gamma, bv]
      simp only [blindAt, Pi.add_apply, Kind.join_add, hd, rd.slid_blind, changeW, join_value, TensorProduct.add_tmul]
      abel
    have de : p.L.prog.delta (w + d) p.L.seen p.L.opened ρ = p.L.prog.delta w p.L.seen p.L.opened ρ := funext fun a => by
      simp only [delta, final, p.L.prog.folded_Y_keep (w := w) (d := d) _ slid_aside fun s a => rd.slid_y s ρ a]
    refine ⟨?_, ?_, by rw [alike_star g hρ same]; simp only [Program.star, de, ga], by rw [(alike_gamma hρ same).2.1, bv]⟩
    · rw [(alike_reach g hρ same).1, (vw hρ _).1, (vw hρ _).1, reach_keep g hρ (fun y _ => rows y) lev]
    · rw [(alike_reach g hρ same).2.1, (vw hρ _).2.1, (vw hρ _).2.1, p.L.prog.error_keep _ hb (by simp only [error_zero laid, rows]) lev le_rfl]
  · rw [rd.table_last B own, m₂]
    congr 1; funext ρ; split_ifs with hρ
    swap
    · rfl
    rw [sh.closing_sum hp' (pp ▸ full') chk hρ, (alike_reach g hρ same).2.2, ((vw hρ _).2.2 _).2, ((vw hρ _).2.2 _).2, op]
    simp only [rd.slid_last, Kind.glue_zero, sub_zero]; rfl
theorem drop_turn (ans : Answered C C' fake ω τ) : Drop C C' fake (ω.1 + turns C C' z τ fake x ω.1, r) τ ↔ Drop C C' fake ω τ := by
  refine exists_congr fun e => and_congr_right fun he => ?_
  obtain ⟨q, a⟩ := e
  cases q with
  | send j p S =>
    refine and_congr_right fun c => exists_congr fun ρ => and_congr_right fun hρ => ?_
    obtain ⟨e, k, -⟩ := h.turned hF sound x ans he c
    simp only [e, (k ρ hρ).1, (k ρ hρ).2.1]
  | _ => rfl
theorem weight_turned (ans : Answered C C' fake ω τ) : (world C C' fake true).weight (ω.1 + turns C C' z τ fake x ω.1, r) τ = (byHand C C' fake).weight
    (ω.1, along C C' z τ fake ω.1 (blinds C C' z τ fake ω.1) + (along C C' z τ fake ω.1 x + scale C C' z τ fake ω.1 r) - total C C' z τ fake ω.1) τ := by
  refine Peeks.World.weight_congr _ _ _ _ fun e he => congrFun (congrArg _ ?_) _
  by_cases plain : ∀ j p S, e.1 = .send j p S → ¬ S.Completes C j p
  · refine (answer_plain plain _).trans ((h.stayW x r he plain 0).trans ?_)
    obtain ⟨q, a⟩ := e
    cases q with
    | send j p S => simp only [byHand, answer, message, plain j p S rfl, and_false, if_false]
    | _ => rfl
  push Not at plain
  obtain ⟨j, p, S, ex, c⟩ := plain
  obtain ⟨q, a⟩ := e
  cases ex
  obtain ⟨-, k, m, m₁, m₂⟩ := h.turned hF sound x ans he c
  have cl := h.closer_eq (a := (j, p)) ⟨S, a, he, rfl, c⟩
  simp only [world, byHand, answer, message, true_and, if_pos c, m₁, m₂, bump]
  congr 2; funext ρ; split_ifs with hρ
  swap
  · rfl
  obtain ⟨-, k₁, k₂, k₃⟩ := k ρ hρ
  simp only [offset, k₁, k₂, k₃, Pi.add_apply, Pi.sub_apply, along, blinds, scale, total, AddMonoidHom.mk'_apply, onClosers, cl, Option.elim_some, if_pos hρ]
  ring
omit hF sound in
theorem law_wide (free : ¬ Drop C C' fake ω τ) (φ : (G.Dg → G.Ver) → ℝ≥0∞) : mean (unif (G.Dg → G.Ver)) (fun r => φ (across C C' z τ fake ω.1 r)) =
    mean (unif (G.Dg → G.Ver)) fun x => mean (unif (G.Dg → G.Ver)) fun r =>
      φ (along C C' z τ fake ω.1 (blinds C C' z τ fake ω.1) + (along C C' z τ fake ω.1 x + scale C C' z τ fake ω.1 r)) := by
  rw [← mean_unif_prod (fun y : (G.Dg → G.Ver) × (G.Dg → G.Ver) => φ (along C C' z τ fake ω.1 (blinds C C' z τ fake ω.1) +
    (along C C' z τ fake ω.1 y.1 + scale C C' z τ fake ω.1 y.2)))]
  have key {rid a} (c : Closer C τ rid a) {ρ} (hρ : ρ ∈ a.2.L.prog.rings) : let w := (z.last rid a.2.L.prog).values C C' fake ω.1
      a.2.L.prog.reach w a.2.L.seen ρ = Ideal.span {a.2.L.prog.error w a.2.L.seen ρ (a.2.L.prog.blocks ρ).length} := by
    obtain ⟨S, m, he, rfl, c⟩ := c
    obtain ⟨p', hp', pp, B, full, -⟩ := h.closing he c
    refine le_antisymm (by_contra fun n => free ⟨_, he, c, ρ, hρ, ?_⟩) ((Ideal.span_singleton_le_iff_mem _).2 (error_mem (pp ▸ good_of h.given h.facts hp') hρ ..))
    simpa only [values_eq h.given h.facts hp' B full, snap_last h.facts hp', ← pp] using n
  have add (y : (G.Dg → G.Ver) × (G.Dg → G.Ver)) : (along C C' z τ fake ω.1).coprod (scale C C' z τ fake ω.1) y = onClosers C C' z τ fake ω.1 fun rid ρ w _ q =>
      y.1 rid ρ * q.L.prog.error w q.L.seen ρ (q.L.prog.blocks ρ).length + y.2 rid ρ * gen (q.L.prog.star w q.L.seen q.L.opened ρ) := by
    funext rid ρ
    simp only [AddMonoidHom.coprod_apply, along, scale, AddMonoidHom.mk'_apply, onClosers, Pi.add_apply]
    cases closer C τ rid with
    | none => simp
    | some a => simp only [Option.elim_some]; split_ifs <;> simp
  refine mean_range _ ((along C C' z τ fake ω.1).coprod (scale C C' z τ fake ω.1)) (le_antisymm ?_ ?_) ⟨(blinds C C' z τ fake ω.1, 0), by simp⟩ φ
  · rintro _ ⟨r, rfl⟩
    simp only [AddMonoidHom.mem_range, add]
    refine mem_onClosers (C := C) (C' := C') (z := z) (τ := τ) (fake := fake) (t := ω.1)
      (f := fun rid ρ w _ q => r rid ρ * gen (q.L.prog.reach w q.L.seen ρ ⊔ q.L.prog.star w q.L.seen q.L.opened ρ)) (g := fun (y : (G.Dg → G.Ver) × (G.Dg → G.Ver)) rid ρ w _ q => y.1 rid ρ * q.L.prog.error w q.L.seen ρ (q.L.prog.blocks ρ).length +
      y.2 rid ρ * gen (q.L.prog.star w q.L.seen q.L.opened ρ)) (B := fun ρ => G.Λ ρ × G.Λ ρ) (fun b => (fun rid ρ => (b rid ρ).1, fun rid ρ => (b rid ρ).2)) (fun ρ b w _ q =>
      b.1 * q.L.prog.error w q.L.seen ρ (q.L.prog.blocks ρ).length + b.2 * gen (q.L.prog.star w q.L.seen q.L.opened ρ)) (fun _ _ _ => rfl) fun rid a c ρ hρ => ?_
    have m := Ideal.mul_mem_left _ (r rid ρ) (gen_mem (a.2.L.prog.reach ((z.last rid a.2.L.prog).values C C' fake ω.1) a.2.L.seen ρ ⊔
      a.2.L.prog.star ((z.last rid a.2.L.prog).values C C' fake ω.1) a.2.L.seen a.2.L.opened ρ))
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 m
    rw [key c hρ] at hu
    rw [← span_gen (Program.star ..)] at hv
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hu
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.1 hv
    exact ⟨(u, v), e⟩
  · rintro _ ⟨y, rfl⟩
    rw [add]
    refine AddMonoidHom.mem_range.2 <| mem_onClosers (g := fun r rid ρ w _ q => r rid ρ * gen (q.L.prog.reach w q.L.seen ρ ⊔ q.L.prog.star w q.L.seen q.L.opened ρ))
      (B := G.Λ) id (fun ρ b w _ q => b * gen (q.L.prog.reach w q.L.seen ρ ⊔ q.L.prog.star w q.L.seen q.L.opened ρ)) (fun _ _ _ => rfl) fun rid a c ρ hρ =>
      Ideal.mem_span_singleton'.1 ?_
    rw [span_gen, key c hρ]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (gen_mem _)))
end Scene
theorem answered_wide {ω : Omega G} (h : (wide C C' fake).weight ω τ ≠ 0) : Answered C C' fake ω τ := fun e he => by
  have := factor_ne h he
  obtain ⟨q, r⟩ := e
  cases q <;> first | trivial | exact this

theorem stepWiden (hF : StepFacts) : StepWiden := by
  intro G C C' X η g fake z τ reach good
  have h : Scene C C' X z τ η := ⟨g, reach, good, hF G C C' X η g z τ reach good.1, stepKept hF G C C' X η g z τ reach good, prior hF g reach good⟩
  let φ (ω : Omega G) := ind (Sound C C' fake ω τ ∧ ¬ Drop C C' fake ω τ)
  have key (t : G.Table) : mean (unif (G.Dg → G.Ver)) (fun x => mean (unif (G.Dg → G.Ver)) fun r => (world C C' fake true).weight (t + turns C C' z τ fake x t, r) τ *
      φ (t + turns C C' z τ fake x t, r)) = mean (unif (G.Dg → G.Ver)) fun r => (wide C C' fake).weight (t, r) τ * φ (t, r) := by
    let ω : Omega G := (t, 0)
    by_cases s : Sound C C' fake ω τ
    swap
    · have a (x r) : φ (t + turns C C' z τ fake x t, r) = 0 := ind_neg fun c => s ((h.sound_turn x ω r).1 c.1)
      have b (r) : φ (t, r) = 0 := ind_neg fun c => s c.1
      simp only [a, b, mul_zero, mean_const]
    by_cases ans : Answered C C' fake ω τ
    · have a (x r) : φ (t + turns C C' z τ fake x t, r) = φ ω := ind_congr (and_congr (h.sound_turn x ω r) (h.drop_turn hF s x r ans).not)
      have b (r) : φ (t, r) = φ ω := rfl
      simp only [a, b, mean_mul_const]
      by_cases c : Drop C C' fake ω τ
      · rw [show φ ω = 0 from ind_neg fun k => k.2 c, mul_zero, mul_zero]
      congr 1
      have w (x r) := h.weight_turned hF s x r ans
      simp only [ω] at w
      simp only [w, h.weight_wide]
      exact (h.law_wide (ω := ω) c fun a => (byHand C C' fake).weight (t, a - total C C' z τ fake t) τ).symm
    · have a₁ (r) : (wide C C' fake).weight (t, r) τ = 0 := by_contra fun n => ans fun e he => by
        have := answered_wide n e he
        obtain ⟨q, a⟩ := e
        cases q <;> exact this
      have a₂ (x r) : (world C C' fake true).weight (t + turns C C' z τ fake x t, r) τ = 0 := by_contra fun n => ans fun e he => by
        have := answered_of_weight n e he
        have s := h.stayW (fake := fake) (ω := ω) x r he
        obtain ⟨q, a⟩ := e
        cases q
        case first => dsimp only at this s ⊢; rwa [s nofun ω.2] at this
        case result => dsimp only at this s ⊢; rwa [s nofun ω.2] at this
        all_goals trivial
      simp only [a₁, a₂, zero_mul, mean_const]
  calc _ = mean (unif (G.Dg → G.Ver)) fun _ => mean (unif (Omega G)) fun ω => (world C C' fake true).weight ω τ * φ ω := (mean_const ..).symm
    _ = mean (unif (G.Dg → G.Ver)) fun x => mean (unif (Omega G)) fun ω => (world C C' fake true).weight (ω.1 + turns C C' z τ fake x ω.1, ω.2) τ *
        φ (ω.1 + turns C C' z τ fake x ω.1, ω.2) :=
      congrArg _ (funext fun x => (mean_inj (h.turn_inj (fake := fake) x) fun ω => (world C C' fake true).weight ω τ * φ ω).symm)
    _ = _ := by
      simp only [mean_unif_prod]
      rw [mean_comm]
      simp only [key, Peeks.World.mass, wide, mean_unif_prod]; rfl

end LargeTables.Engine.Move
