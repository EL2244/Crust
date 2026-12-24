import Graupel.Proof.Strong.Release.Agrees
import Graupel.Turns.Keys.Strong.Proof.Tokens.AgreesStep
import Graupel.Turns.Keys.Strong.Proof.Tokens.Waits
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: an attempt that the layer guard lists was locked by all honest
members, at the point that one of them noted -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_map)
open Graupel.Proof.Up (first_under fix_comp kept_law)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole.Wide (Tokens.Call.isOra Tokens.Op.isOra)
open Graupel.Proof.Two.Whole.Wide.Tokens (Ground Memory Links Cells names pads)
open Graupel.Proof.Two.Whole.Wide.Tokens.Ground (Dead empty early left₀ left_fin)
open Graupel.Proof.Up.Held (added val_le_dead)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Disks Ask)
open Graupel.Release.Marks (against given)
open Graupel.Release.Marks.Above (leaves_fst)
open Graupel.Tamper (any early_all Begun begun_shared)
open Graupel.IdealKeygen (bare blank chance_boxed' chance_relayed' twice_le worth_mapped ahead ahead_all)
open WithTokens.Agrees (inv_begun)
namespace Agrees
variable {D D₀ ρ : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}
theorem profile_guard (R : Rosters S) : (guard₀ R).Profile Ask.isOra Ask.isOra id := by
  rintro (_ | ⟨z | _ | _ | _ | _ | _ | _, r, n⟩ | _ | _ | _) s hx <;> try cases hx
  exact ⟨ask (.sum (.ora z) r n), rfl, fun _ => weigh_below rfl le_rfl⟩
variable (R : Rosters S) (N : Links S) (H : ℕ)
section
variable (g : (z : Cells C E) → z.Ans S)
/-- The comparison from any keys and any records of the first committee, with no run. -/
theorem rest (κ : Up.Keys E) {d} (h : Begun R d) (p) :
    val (leftTop R N g H).host (leftTop R N g H).fin p (((κ.table, empty none), [], []), left₀ κ d) ≤
      val (rightTop R N g H).host (rightTop R N g H).fin p
        ((κ.table, empty none), (κ.table, early 0), (κ, ⟨0, [], fun _ => none, fun _ => none, []⟩), (κ, .start, d), []) := by
  refine val_le_dead (σ := (leftTop R N g H).σ) (τ := (rightTop R N g H).σ) (fun X Y => ∃ γ : Up.Keys E × Seen S,
    (X = (((κ.table, empty none), [], []), left₀ κ d) ∧ Y = ((κ.table, empty none), (κ.table, early 0), γ, (κ, .start, d), []) ∧
      Ties ⟨R, N, g, κ, 0⟩ ([], []) (fun _ _ _ => False) (early 0) (γ, (κ, .start, d), [])) ∨
    ∃ e s w L, let G : Ground C S := ⟨R, N, g, κ, e⟩; X = (((κ.table, s), L), G.left w) ∧
      Y = ((κ.table, s), (κ.table, w.toLate), γ, (G.right w).2) ∧ G.Inv s w ∧ Pointed G s w L.2 ∧
      Ties G L (Spots G w.lots) w.toLate (γ, (G.right w).2))
    (fun X => Dead R N X.2 ∨ C.tries < (Whole.Wide.Tokens.opened N X.1.1.2.log).ncard) ?_ ?_ ?_ ?_ p _ _
    ⟨_, .inl ⟨rfl, rfl, ⟨rfl, rfl, .start⟩, nofun, nofun, List.nil_subset _⟩⟩
  · intro x s d r m
    obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    let G : Ground C S := ⟨R, N, g, s.2.1.1, 0⟩
    have := kept_law (H := G.HL) (P := fun t => Dead R N s.2 → Dead R N t) (P' := fun r => s.1.1.2.log ⊆ r.2.1.2.log)
      (fun y t e r m d => G.stay y t (e d) r m) (Commit.leaves_then (P := fun r => s.1.1.2.log ⊆ r.1.2.log)
        (leaves_fst (answering_fst R N _ x s.1.1.2 ▸ Ground.answer_log R N _ x s.1.1.2)) fun _ k => k) s.2 id u mu
    exact d.imp this.1 fun l => l.trans_le (Set.ncard_le_ncard (fun _ ⟨e, m, v⟩ => ⟨e, this.2 m, v⟩) (Set.toFinite _))
  · exact fun o ⟨⟨s, L⟩, t⟩ d => (fin_left ..).trans ((left_fin ..).trans (if_neg fun c => d.elim c.2 c.1.2.2.not_gt))
  · rintro x _ _ F F' ⟨γ, ⟨rfl, rfl, tie⟩ | ⟨e, s, w, L, rfl, rfl, z, pin, tie⟩⟩ le zero
    · let G : Ground C S := ⟨R, N, g, κ, 0⟩
      have none : closings (C := C) (empty none : Memory S) x = [] := by cases x <;> rfl
      have same (T) : answering R N T x (empty .none) = (·, []) <$> Whole.Wide.Tokens.answer R N T x (empty .none) := by
        cases x <;> rfl
      refine (step_left G H ..).trans_le (le_of_le_of_eq ?_ (step_right G H ..).symm)
      rw [none, same, val_map]
      refine le_trans (Ground.before G _ x (F' := fun r t => ⨅ γ', ⨅ _ : Ties G ([], []) (fun _ _ _ => False) t.1.2 (γ', t.2),
        F' (r.1, (κ.table, r.2), t.1, γ', t.2)) (fun r => le_iInf₂ fun γ' u => le _ _ _ ⟨γ', .inl ⟨rfl, rfl, u⟩⟩)
        (fun r e => le_iInf₂ fun γ' u => le _ _ _ ⟨γ', .inr ⟨e, _, _, _, rfl, rfl, inv_begun ⟨R, N, g, κ, e⟩ h,
          ⟨nofun, fun _ m => (List.not_mem_nil m).elim⟩, u.errors⟩⟩) _) ?_
      exact Ties.calm (t := ((κ.table, early 0), γ, (κ, .start, _), [])) (T := added κ.table 0) (s := empty .none) tie rfl x
        (fun _ _ _ _ _ _ e => nomatch e) (fun _ _ _ _ _ _ _ _ _ e => nomatch e) _ _ fun r t u =>
        iInf₂_le t.2.1 (by rw [none] at u; exact u.2)
    let G : Ground C S := ⟨R, N, g, κ, e⟩
    refine (step_left G H ..).trans_le (le_of_le_of_eq ?_ (step_right G H ..).symm)
    rw [z.ran.errors]
    let Y (r : x.Reply × Memory S) (t : Ground.Right C S) := ⨅ γ', ⨅ _ : Ties G (closings s x ++ L.1, L.2)
      (fun W i y => Spots G w.lots W i y ∨ (Clean G w.lots W i → Spots G t.1.2.lots W i y)) t.1.2 (γ', t.2),
      F' (r.1, (κ.table, r.2), t.1, γ', t.2)
    refine le_trans (avg_le_avg fun r m => (if_pos (left_keeps pin.1 x _ r m)).ge) (le_trans (sim_answering names z x
      (fun r t => if Steady G w.lots t.1.2.2.1 ∧ Noted r.1.2 (r.2 ++ L.2) then
        F (r.1.1, ((κ.table, r.1.2), closings s x ++ L.1, r.2 ++ L.2), t) else 0) (fun r => Y r.1) (fun r w' ⟨p, new⟩ => ?_)
      fun r t d => (congrArg (ite _ · 0) (zero _ _ (.inl d))).trans (ite_self 0)) ?_)
    swap
    · refine ((val_map G.HR Y _ Prod.fst _).symm.trans (congrArg (Hop.val G.HR Y · (G.right w)) (answering_fst ..))).trans_le ?_
      exact tie.step z pin x _ _ fun r t u => iInf₂_le t.2.1 u.2
    split_ifs with b
    swap; · exact zero_le
    by_cases a : G.Alive r.1.2 w'
    · have keeps := (b.1.2 a.2.1 z.sealed.apart).1
      have z' := p a
      refine le_iInf₂ fun γ' u => le _ _ _ ⟨γ', .inr ⟨e, r.1.2, w', _, rfl, rfl, z',
        ⟨b.2, fun n m => (List.mem_append.1 m).elim (new n) fun m => (pin.2 n m).keeps keeps⟩,
        u.weaken r.2 fun W i k y c => Or.rec (·.keeps keeps) fun v => v fun j bad h y o => ?_⟩⟩
      obtain ⟨⟨_, _⟩, sent⟩ := Option.isSome_iff_exists.1 (z'.padded.content _ _ _ _ c).1
      exact z'.clean_w names (z'.alive.1 _ (z'.padded.sent _ _ _ _ sent).1) bad h y (keeps.opened _ _ _ o)
    · refine (zero _ _ ?_).trans_le zero_le
      by_contra n
      simp only [Dead, not_or, not_not, not_lt] at n
      exact a ⟨n.1.2, n.1.1, n.2⟩
  · rintro o _ _ ⟨γ, ⟨rfl, rfl, tie⟩ | ⟨e, s, w, L, rfl, rfl, z, -, tie⟩⟩
    exacts [last_le H R N g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie.freed .nil,
      last_le H R N g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie.freed z.drawn.once]
/-- A call of an oracle gets one answer in both games and changes no state. -/
theorem ora (κ : Up.Keys E) (d T T' γ x F F') (hx : Tokens.Call.isOra x) (le : ∀ r, F (r, ((T, empty none), [], []), left₀ κ d) ≤
      F' (r, (T, empty none), (T', early 0), γ, (κ, .start, d), [])) :
    avg ((leftTop R N g H).host x (((T, empty none), [], []), left₀ κ d)) F ≤
      avg ((rightTop R N g H).host x ((T, empty none), (T', early 0), γ, (κ, .start, d), [])) F' := by
  refine (step_left ⟨R, N, g, κ, 0⟩ H ..).trans_le (le_of_le_of_eq ?_ (step_right ⟨R, N, g, κ, 0⟩ H ..).symm)
  cases x <;> try cases hx
  refine ((val_map ..).trans (val_map ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (ora_val ..)).symm)
  exact Ground.ora_le _ _ _ rfl le
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
section
variable (g : (z : Cells C E) → z.Ans S)
abbrev leftMove (d : D) (s : (leftTop R N g H).σ) : Bool × (leftTop R N g H).σ :=
  (pass d s.2.1.1, ((tab d s.1.1.1, s.1.1.2), s.1.2),
    (low d s.2.1.1, (s.2.1.2.1.1, disks d s.2.1.1 s.2.1.2.1.2), s.2.1.2.2), s.2.2)
abbrev rightMove (d : D) (s : (rightTop R N g H).σ) : Bool × (rightTop R N g H).σ :=
  (pass d s.2.2.2.1.1, (tab d s.1.1, s.1.2), (tab d s.2.1.1, s.2.1.2), (low d s.2.2.1.1, s.2.2.1.2),
    (low d s.2.2.2.1.1, s.2.2.2.1.2.1, disks d s.2.2.2.1.1 s.2.2.2.1.2.2), s.2.2.2.2)
end
theorem agrees_le [Nonempty ρ] [Nonempty (Up.Keys E)] (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) (blank κ.table) = k.table) (B) :
    let L := middle₀ R N C H; let L' := Whole.Pass.holders R C H given
    (Up.Pad.ideal (pads R N)).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last)
      Tokens.Op.isOra (Prod.map blank id) cut fun d κ s => ((s.1.1, disks d κ s.1.2), s.2)).run ((Waits.lists R N tab refill C).run B)) ≤
    (once Up.Tokens.Draws.dist false).chance ((IdealKeygen.keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last)
      Ask.isOra id id fun d κ s => (s.1, disks d κ s.2)).run ((IdealKeygen.relayed (Tamper.passing (guard₀ R) Ask.isOra any
        (none, []) id fun (d : D) s => pure (low d s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) cut fun κ s => (s.1, κ, s.2.2)).run
        ((IdealKeygen.relayed (Tamper.passing (Whole.Wide.Tokens.toHanded R N C Sign.Output) Tokens.Op.isOra any none id
          fun (d : D) s => pure (tab d s.1, s.2)) (onBelow Tokens.Op.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run
          ((IdealKeygen.relayed (Tamper.passing (Whole.Wide.Tokens.control R N C Sign.Output) Tokens.Call.isOra any (none, []) id
            fun (d : D) s => pure (tab d s.1, s.2)) (onBelow Tokens.Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run B)))) := by
  intro L L'
  have := @Ground.cells_countable E S C
  have : IsEmpty (Whole.Wide.Tokens.control R N C Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (booking R N C).Z := inferInstanceAs (IsEmpty Empty)
  refine (chance_boxed' L (Up.Pad.ideal (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s.1)) (fun _ _ => rfl)
    (fun _ => rfl) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_boxed' L' (once Up.Tokens.Draws.dist false) (fun b s => b && decide s.Nodup) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).symm)
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (guard₀ R) _ (profile_guard R)
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2)) (fun _ => rfl) _).symm
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Whole.Wide.Tokens.toHanded R N C Sign.Output) _
    (Whole.Wide.Tokens.counts_toHanded R N C Sign.Output).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) (fun _ _ => trivial)
    _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _ (fun y => (Prod.map blank id y.1, (), (blank y.2.1.1, y.2.1.2), y.2.2)) (fun y => ?_) _).symm
  swap
  · have e : (Whole.Wide.Tokens.toHanded R N C Sign.Output).first (bare y.1.1, y.1.2) = (fun r => (Prod.map blank id r.1, blank r.2.1, r.2.2)) <$>
        (Whole.Wide.Tokens.toHanded R N C Sign.Output).first y.1 := rfl
    refine (congrArg (fun p => _ <$> Prog.serve _ p _) e).trans ((congrArg _ (Common.serve_map ..)).trans (Tamper.mm ..))
  refine (chance_relayed' (no := any) (no' := any) (booking R N C) _ (counts_booking R N C).profile
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le
    (le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Whole.Wide.Tokens.control R N C Sign.Output) _
    (Whole.Wide.Tokens.counts_control R N C Sign.Output).profile (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y : _ × (_ × _) × (_ × _) × _ => (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), (blank y.2.2.1.1, y.2.2.1.2), y.2.2.2))
    (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := Ground.leftPart C R N H (fun (a : Sign.Output) _ _ => a) (against [])
  refine twice_le B _ _ (Up.Part.bare (Γ := L.comp (Up.Pad.ideal (pads R N))) ⟨p.e, p.m, p.inj, p.law⟩ _) ((guardPart C H R N).bare _)
    (fun g => worth_mapped (M := leftTop R N g H) ?_ rfl (leftMove R N H pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := rightTop R N g H) ?_ rfl (rightMove R N H pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      ((fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (fix_comp ..) (none _))))) (none _))
  refine ((first_under ..).trans ((congrArg _ (funext fun _ => val_map ..)).trans ((first_under ..).symm.trans
    (Ground.left_first R N g H (fun a _ _ => a) (against []) fun y => ahead (leftTop R N g H) Tokens.Call.isOra any
      (leftMove R N H pass low disks tab g) _ _ (B ((blank y.2.1.1).toPublic, y.1.2)) () (((blank y.2.1.1, y.2.1.2), [], []), y.2.2))))).trans_le
    (le_of_le_of_eq ?_ (first_right ..).symm)
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
  simp only [Ground.start_table g m]
  refine ahead_all (M := leftTop R N g H) (M' := rightTop R N g H) (ora R N H g κ _ _ _ _) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  refine early_all (M := leftTop R N g H) (M' := rightTop R N g H) (ora R N H g k _ _ _ _) (fun d q h => ⟨h, ?_⟩) _
  have := rest R N H g (low d k) (keep d k _ (begun_shared R (S.whole κ) a)) q
  rw [table, ← filled c κ k mk] at this
  exact this
end Agrees
theorem agrees_holds : Agrees := fun E F Z o C _ B => Agrees.agrees_le (rosters E Z C) (links F Z C) 0 Tamper.Change.passes Tamper.Change.low
  (Tamper.Change.records E (Z.f + 1) Z.N C) Tamper.Change.below (low o) IdealKeygen.halves IdealKeygen.below (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩)
  (fun _ _ _ m => (WithTokens.low_facts m).1) B
end Graupel.Turns.Keys.Strong.Tokens
