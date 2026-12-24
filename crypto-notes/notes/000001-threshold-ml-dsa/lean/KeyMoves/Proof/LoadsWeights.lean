import KeyMoves.Proof.LoadsPoly
import KeyMoves.Proof.LoadsCourse
import KeyMoves.Proof.LoadsQuiet

/-! # The weights of Verdict rarely hide a false reply -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t δ : Pos T → Val T} {st s : State T}

/-- The true shift less the reply. -/
def State.miss (st : State T) (D : Design T) (k : ℕ → T.V) (t : Pos T → Val T) (y : T.Name × T.V) : T.V := let o := D.orderOf y.1
  k (D.keyOf o.gen) - st.sumAt D t o.su (.mask y.1) (·.1.1) 0 - y.2
def weightsAt (D : Design T) (y : T.Name × T.V) : Pos T := (some .common, D.H (.weights (D.H (.chain y.1 y.2))))
/-- Its weighted sum. -/
def State.check (st : State T) (D : Design T) (k : ℕ → T.V) (t : Pos T → Val T) (y : T.Name × T.V) : T.B :=
  (D.ring (D.orderOf y.1).K).weigh (t (weightsAt D y)).2 (st.miss D k t y)
/-- The name and the reply whose weights an act reads. -/
def Act.reply (D : Design T) : Act T → Option (T.Name × T.V)
  | .weights o e => some (D.H (.order o), e)
  | .sendVerdict _ name e => some (name, e)
  | _ => none
def Opens (D : Design T) (C : Picks T) (y : T.Name × T.V) (x : Act T) (s : State T) : Prop := x.reply D = some y ∧ ∃ r, Can (step D C 0 x s) r
abbrev Stop (T : Sorts) := Option (Act T) × (State T × (ℕ → T.V)) × List (Act T × State T × (ℕ → T.V))
/-- The next act reads these weights for the first time. -/
def Unread (D : Design T) (C : Picks T) (b : Stop T) (y : T.Name × T.V) : Prop := b.1.bind (·.reply D) = some y ∧ ∀ z ∈ b.2.2, ¬ Opens D C y z.1 z.2.1
def LuckyWeights (D : Design T) (C : Picks T) (b : Stop T) (t : Pos T → Val T) : Prop :=
  ∃ y, Unread D C b y ∧ b.2.1.1.miss D b.2.1.2 t y ≠ 0 ∧ b.2.1.1.check D b.2.1.2 t y = 0

theorem State.shift_none (st : State T) : st.shift { own := 0 } = st := by
  have run (r : Run T) (p n) : r.shift { own := 0 } p n = r := by
    have : (r.row.mapIdx fun _ c => c) = r.row := List.ext_getElem (by simp) fun _ _ _ => by simp
    simp [Run.shift, this]
  have row (x : Stored T) (p n) : x.shift { own := 0 } p n = x := by simp [Stored.shift]
  simp [State.shift, Local.shift, run, row]
theorem State.miss_congr {t' y} (h : ∀ key su U name, t (some key, D.H (.seed su U (.mask name))) = t' (some key, D.H (.seed su U (.mask name)))) :
    st.miss D k t y = st.miss D k t' y := by simp only [State.miss, State.sumAt_congr fun key U => h key _ U _]
/-- One entry moves in its last part. -/
def weightMover (s : T.S) : Mover (Pos T) T where
  still o := {z | z ≠ o}
  by_ o _ z := if z = o then (0, s) else 0
  zero _ _ _ h := if_neg h
  reads _ _ _ _ := rfl
theorem compat_weights (hH : Injective D.H) {y x} (a : T.S) (h : ¬ Opens D C y x s) :
    Compat D C { own := 0 } k t ((weightMover a).by_ (weightsAt D y) t) s x := by
  have off {key w} (h : w ≠ .weights (D.H (.chain y.1 y.2))) : (weightMover a).by_ (weightsAt D y) t (some key, D.H w) = 0 :=
    if_neg fun e => h (hH (Prod.ext_iff.1 e).2)
  have other {name e} (r : x.reply D = some (name, e)) (k') (e' : step D C k' x s = step D C 0 x s) (acc : (val t (step D C k' x s)).isSome = true) :
      Word.weights (D.H (.chain name e)) ≠ .weights (D.H (.chain y.1 y.2)) := fun n => by
    obtain ⟨rfl, rfl⟩ := Word.chain.inj (hH (Word.weights.inj n))
    obtain ⟨r', e⟩ := Option.isSome_iff_exists.1 acc
    exact h ⟨r, r', e' ▸ .of_val e⟩
  refine compat_quiet (fun key w hw => off (by rintro rfl; cases hw)) (fun z => by simp only [weightMover]; split <;> rfl) fun hx => ?_
  cases x <;> simp only [Act.late, reduceCtorEq] at hx
  case sendVerdict p name e =>
    intro acc l _ x _ K j _ R g α y' z P
    refine ⟨by rw [off (other rfl k rfl acc)]; rfl, fun v _ => ?_⟩
    simp [Setup.drawnV, Setup.paddingV, off]
  case testVerdict => exact fun _ => rfl
  case look key w =>
    intro acc
    obtain ⟨⟨o, s'⟩, e⟩ := Option.isSome_iff_exists.1 acc
    cases Did.of_val e with | look _ other => exact off (other _)
  case weights => exact fun acc => off (other rfl k rfl acc)
  case stream => exact fun _ _ _ => off nofun

theorem weights_rare (hD : D.Ok e₁ e₂ e₃) (A : Environment T (Option (Act T))) :
    ∃ I₀, ∀ I, I₀ ⊆ I → eager I (course D C A) (LuckyWeights D C) ≤ e₂ := by
  have hH := hD.names
  let sig (b : Stop T) : Pos T := ((b.1.bind (·.reply D)).map (weightsAt D)).getD (none, D.H .none)
  have hsig {b y} (u : Unread D C b y) : sig b = weightsAt D y := by simp only [sig, u.1]; rfl
  obtain ⟨I₀, c, mem⟩ := exists_cover_at (course D C A) sig
  refine ⟨I₀, fun I hI => le_trans (eager_mono (W' := fun b t => sig b ∈ I ∧ LuckyWeights D C b t) fun t b e w => ⟨b, e, hI (mem t b e), w⟩) ?_⟩
  have same {t b y} (e : tabVal t (course D C A) = some b) (u : Unread D C b y) (a : T.S) : ∃ b',
      tabVal (t + (weightMover a).by_ (sig b) t) (course D C A) = some b' ∧ b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧ Unread D C b' y := by
    rw [hsig u]
    obtain ⟨b', e', u₁, u₂, -, u₃⟩ := course_shift (σ := { own := 0 }) rfl e fun z hz _ _ _ _ => compat_weights hH a (u.2 z hz)
    simp only [State.shift_none] at u₂ u₃
    refine ⟨b', e', u₁, u₂, u₁ ▸ u.1, fun z hz => ?_⟩
    obtain ⟨z', hz', v₁, v₂⟩ := u₃ z hz
    rw [v₁, v₂]; exact u.2 z' hz'
  refine orbit_le (c.mono hI) weightMover (fun o => {z | z ≠ o}) (fun _ => rfl) (fun a a' o t => ?_) sig (fun b _ => ∃ y, Unread D C b y) _
    (fun _ _ _ _ h => h) (fun b t t' h h' w => ?_) (fun _ _ ⟨_, y, u, _⟩ => ⟨y, u⟩) (fun t b a e ⟨y, u⟩ => ?_) (hD.rings (D.home 0).1.profile).errors.2.1
    fun t b e ⟨y, u⟩ => ?_
  · funext z; simp only [weightMover, Pi.add_apply]; split <;> simp
  · rwa [← show t = t' from funext fun z => by by_cases n : z = sig b; exacts [h z (n ▸ w.1), h' z n]]
  · obtain ⟨b', e', u₁, -, u'⟩ := same e u a
    exact ⟨b', e', ⟨y, u'⟩, (hsig u').trans (hsig u).symm⟩
  · by_cases n : b.2.1.1.miss D b.2.1.2 t y = 0
    on_goal 2 => refine le_trans (share_mono fun a ⟨b', e', _, y', u', n', w⟩ => ?_) ((share_onto (AddMonoidHom.id _) surjective_id (t (weightsAt D y)).2 _).le.trans
      ((hD.rings (D.orderOf y.1).K.setting.profile).weigh _ n))
    on_goal 1 => refine (share_false fun a ⟨b', e', _, y', u', n', w⟩ => ?_).le.trans (hD.rings (D.home 0).1.profile).errors.2.1
    all_goals
      obtain ⟨b'', e'', u₁, u₂, u''⟩ := same e u a
      cases e'.symm.trans e''
      cases u'.1.symm.trans u''.1
      have m : b.2.1.1.miss D b.2.1.2 (t + (weightMover a).by_ (sig b) t) y = b.2.1.1.miss D b.2.1.2 t y :=
        State.miss_congr fun _ _ _ _ => by simp [weightMover, hsig u, weightsAt, hH.eq_iff]
      rw [u₂] at n' w
    · exact n' (m.trans n)
    · rw [State.check, m] at w
      simpa [weightMover, hsig u, Design.ring] using w

end KeyMoves
