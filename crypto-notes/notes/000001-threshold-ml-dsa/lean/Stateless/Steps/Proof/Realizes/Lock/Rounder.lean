import Stateless.Steps.Proof.Realizes.Lock.Unmask
import Stateless.Steps.Proof.Realizes.Lock.Clear
/-! # Two runs in step: reply `E + 4`

The other evaluator's halves of `η` are true, by its record or by the dealer's MAC. So the real output is what the game of sessions
shows. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Stateless.Sessions (Index Item Book label)
open Honest (at_lt output_congr)

variable {P : Setup} {X : Fix P} {s : Sess} {y : Place} {a : St P} {mu : Bytes} {views : ℕ → B64} {slots : ℕ → Slots}
  {z : Run P Unit} {msg : Msgs P} {stA stB : ℕ → Planes} {g : Index → Vec 5 (ZMod 8)}
/-- On the true halves of `η`, the output is what the game of sessions shows. -/
theorem Placed.output (A : X.Placed X.one a s mu views slots y (s.C.E + 3) z msg) (hv : s.Valid) (hy : y ≠ 0)
    (hh : halfE X.one.F X.A s (label mu) y { z with views, stA, stB } = halfE X.one.F X.A s (label mu) y z)
    (hg : s.kind = .attempts → ∀ x ∈ s.list, g x.1 = X.g (label mu) x.1) {x : Planes}
    (hx : topsIn x = topsOf s (X.canon X.one.F a.2.S s (label mu) views (s.C.E + 1) (across y))) {it : Item} (hi : it ∈ s.list)
    {i : Fin 1536} (lt : (i : ℕ) < s.width) :
    outOf X.one.F X.A s (label mu) g y { z with views, stA, stB } x it i = (X.shown s mu).1 it i := by
  have hu : s.Uses _ i := ⟨(hv.place hi).1, lt⟩
  have tr := A.own.truth hy rfl
  rw [canon_congr fun m hm => A.seen m (by omega)] at tr
  have sh := shown_at (X := X) hv mu hu
  rw [(hv.place hi).2] at sh
  rw [sh, outOf, publicPart_true hg hu, hh, (tr _ i hu).1]
  refine (output_congr _ _ fun t ht => ?_).trans (canon_output (F := X.one.F) (S := a.2.S) (views := views) (n := s.C.E + 1) ..)
  have h4 := s.order.κ_le
  have e := congrFun₃ hx (Fin.ofNat 64 (s.list.idxOf it)) i ⟨t, by omega⟩
  rw [topsOf, if_pos ⟨hu, ht⟩] at e
  rw [(tr _ i hu).2 _ (topAt_lt ht), (at_lt x _ i (by omega : t < 256)).trans e]
  rcases place_cases hy with rfl | rfl
  exacts [rfl, add_right_comm _ _ _]
/-- An honest evaluator sent its true halves of `η`. -/
theorem Placed.tops (A : X.Placed X.one a s mu views slots (across y) (s.C.E + 3) z msg) (hy : y ≠ 0) :
    topsIn (msg (s.C.E + 3) (across y) y).1 = topsOf s (X.canon X.one.F a.2.S s (label mu) views (s.C.E + 1) (across y)) := by
  have tr := A.own.truth (across_ne_zero y) rfl
  have um := (A.own.unmasked (across_ne_zero y) rfl).2
  rw [canon_congr fun m hm => A.seen m (by omega)] at tr
  rw [across_across hy] at um
  rw [um, topsIn_planesOf]
  exact topsOf_congr fun k i hu t => congrArg (s.C.eta · t) (tr k i hu).1
theorem shown_memo {V η t} : (X.two.um s mu y V η t).2.2 = X.shown s mu := by
  simp only [two]; split_ifs <;> rfl
/-- In a session for nonces, an output that is the shown one holds the true roundings. -/
theorem rounded_true (hv : s.Valid) (hk : s.kind = .nonces) {o : Rounded}
    (h : ∀ x ∈ s.list, ∀ i : Fin 1536, (i : ℕ) < s.width → o x i = (X.shown s mu).1 x i) {x : Item} (hx : x ∈ s.list) :
    o.g x.1 = X.g (label mu) x.1 := by
  have v := hv.2.2
  rw [hk] at v
  obtain ⟨r, hr, -, h2⟩ := Sess.mem_list.1 hx
  have e : (x.1, 0) = x := Prod.ext rfl (Fin.ext (by rw [v.1 _ r hr] at h2; exact (Nat.lt_one_iff.1 h2).symm))
  funext i
  rw [Rounded.g, e, h x hx _ (by simp only [Sess.width, hk]; exact i.isLt)]
  simp only [shown, hk, Fin.val_castLE, i.isLt, dite_true, Option.mem_def.1 hr, Option.isSome_some, if_true, ZMod.natCast_zmod_val]
  rfl

theorem late_four {Memo : Type} {F settle A l inbox} {z : Run P Memo} {m : Memo} (e : z.memo = some m) :
    late F settle A s l g y (s.C.E + 4) inbox z = rounder F settle A s l g y m inbox z := by
  rw [late, if_neg (by omega), e]
  exact if_pos rfl

/-- **Reply `E + 4`.** -/
theorem rounderSpec (ops : X.OpSpecs) (hi : X.InvSpec) (hs : X.SignSpec) : X.RounderSpec := by
  intro D z a b s y g slots d old old' w w' inbox inbox' mu R ask through
  have hy := ask.place
  have ho := across_ne_zero y
  have st := R.started
  obtain ⟨ρ, eρ, -, -, -, -, -, -, -, -, ew, ew', -, hd⟩ := R.prev (s.C.E + 3) rfl
  obtain ⟨V, sA, sB, rfl⟩ : ∃ V sA sB, w = { ρ.one.z with views := V, stA := sA, stB := sB } := ⟨_, _, _, ew⟩
  obtain ⟨sA', sB', rfl⟩ : ∃ sA sB, w' = { ρ.two.z with views := V, stA := sA, stB := sB } := ⟨_, _, ew'⟩
  clear ew ew'
  dsimp only at eρ hd
  have H : Hist a.T s.blank (label mu) V slots (s.C.E + 4) := R.drewA.hist
  obtain ⟨A, B, rel, -⟩ := R.inv.placed eρ R.blank st.length (H.take (Nat.le_succ _)) (Nat.le_add_right _ 2)
  have mA : ρ.one.z.memo = some () := (A.own.unmasked hy rfl).1
  have mB : ρ.two.z.memo = some (X.shown s.blank mu) := (B.own.unmasked hy rfl).1.trans (congrArg _ shown_memo)
  have due : s.blank.Due (s.C.E + 3) (across y) y := Sess.due_three.2 ⟨ho, (across_across hy).symm⟩
  rw [late_four (m := ()) (by exact mA), late_four (m := X.shown s.blank mu) (by exact mB), rounder, rounder]
  rcases hd.sealed_or due with ⟨u, u'⟩ | ⟨mo, mo', eo, eo', ko⟩
  · rw [bodyFrom_not u, bodyFrom_not u']
    exact Both.pure ⟨R.inv, .rfl, .rfl, .rfl, .inl ⟨rfl, rfl⟩⟩
  have fromD (h : s.S.D ≠ X.J) := A.own.fromD hy (Nat.le_succ _) h
  have etas (k : s.party (across y) = X.J) := (fromD fun e => ho (st.valid.party_inj (k.trans e.symm))).2.2 k
  rw [canon_congr (n := s.blank.C.E + 1) fun m hm => A.seen m (hm.trans (Nat.le_add_right _ 2)),
    A.seen (s.blank.C.E + 1) (Nat.le_add_right _ 2)] at etas
  have same : (mo'.1 = mo.1 ∧ mo'.2.2.2.2.2.1 = mo.2.2.2.2.2.1) ∧ (s.party (across y) ≠ X.J →
      topsIn mo.1 = topsOf s.blank (X.canon X.one.F a.2.S s.blank (label mu) V (s.C.E + 1) (across y))) := by
    split_ifs at ko with k
    · exact ⟨ko ▸ ⟨rfl, rfl⟩, fun c => absurd k c⟩
    obtain ⟨ρ', e, rfl, rfl⟩ := ko
    obtain ⟨A', -, rel', -⟩ := R.inv.placed e R.blank st.length (H.take (Nat.le_succ _)) (Nat.le_add_right _ 2)
    have both : s.S.E₁ ≠ X.J ∧ s.S.E₂ ≠ X.J := by
      have := st.honest
      rcases place_cases hy with rfl | rfl
      exacts [⟨this, k⟩, ⟨k, this⟩]
    have := (rel'.gave _ le_rfl y due).masks both.1 both.2 rfl
    exact ⟨⟨this.1.symm, this.2.symm⟩, fun _ => A'.tops hy⟩
  rw [bodyFrom_of eo, bodyFrom_of eo', pure_bind, pure_bind, same.1.1, same.1.2, ← bind_assoc, ← bind_assoc]
  refine Both.obind ((ops a b R.inv.twins).1.etaCheck (s.party (across y)) (V (s.C.E + 1)) (topsIn mo.1) mo.2.2.2.2.2.1
    fun k => Option.ne_none_iff_exists'.2 ⟨_, etas k⟩) fun o o' a' b' q => ?_
  have keep {a' b'} (went : X.Went Calm a b a' b') : X.Inv D z a' b' := hi.moves D z a b a' b' ∅ R.inv went fun _ h => h.elim
  rcases q with ⟨rfl, rfl, went⟩ | ⟨_, _, rfl, rfl, went, -, -, q⟩
  · exact .inl ⟨rfl, rfl, keep went, went.one, went.two, went.book ▸ .rfl, .inl ⟨rfl, rfl⟩⟩
  refine .inr ⟨_, _, rfl, rfl, ?_⟩
  have out := @Placed.output P X s.blank y a mu V slots ρ.one.z ρ.one.msg sA sB g A st.valid hy
    (A.redrawn hy (Nat.le_add_right _ 3) R.drewA) ask.true' mo.1 (by
      by_cases k : s.party (across y) = X.J
      exacts [Option.some.inj ((q k).symm.trans (etas k)), same.2 k])
  have told {o o'} (h) : X.Told D z a b s y g (s.C.E + 4) { ρ.one.z with views := V, stA := sA, stB := sB }
    { ρ.two.z with views := V, stA := sA', stB := sB' } o o' a' b' := ⟨keep went, went.one, went.two, went.book ▸ .rfl, .inr h⟩
  have through : X.Through b'.2 s y := went.book ▸ through
  by_cases k : s.kind = .nonces
  · rw [if_pos k, if_pos k]
    have gA {x} (hx : x ∈ s.list) := rounded_true (X := X) (s := s.blank) st.valid k (fun _ h _ => out h) hx
    have gB {x} (hx : x ∈ s.list) := rounded_true (X := X) (s := s.blank) (mu := mu) st.valid k (fun _ _ _ _ => rfl) hx
    refine Both.pure (told ⟨_, _, rfl, rfl, ?_, ⟨⟨mA, mB⟩, fun c => ?_, fun _ c => by omega⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      fun _ _ => nofun, fun f hf => ?_⟩)
    · exact congrArg (Said.mk _ · _) (List.map_congr_left fun x hx => congrArg _ ((gB hx).trans (gA hx).symm))
    · cases k.symm.trans c
    · dsimp only at hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
      exact ⟨through.2 k x hx, fun ν g' e => (Known.rounded.inj e).2.symm.trans ((Known.rounded.inj e).1 ▸ gA hx)⟩
  have k' : s.kind = .attempts := by rcases c : s.kind with _ | _; exacts [absurd c k, rfl]
  have agree : X.Agree b'.2 (ctxOf s (label mu) g y ρ.one.z) (ctxOf s (label mu) g y ρ.two.z)
      (outOf X.one.F X.A s (label mu) g y { ρ.one.z with views := V, stA := sA, stB := sB } mo.1) (X.shown s.blank mu) := by
    refine ⟨⟨rfl, rfl, rfl⟩, hy, st.valid, k', rfl, st.honest, ask.true' k', rfl, fun x hx => funext fun i => out hx ?_, ?_,
      through.1 k'⟩
    · simp only [Sess.width, Sess.blank_kind, k']; exact i.isLt
    · split_ifs with c
      exacts [((rel.checks hy (Nat.le_succ _)).2.2.2.2.2 c).symm, (fromD c).2.1 k']
  rw [if_neg k, if_neg k]
  by_cases h2 : y = 2
  · obtain ⟨m6, e, e', c⟩ := hs.six b'.2 _ _ _ (X.shown s.blank mu).1 _ agree h2
    rw [if_pos h2, if_pos h2, OptionT.run_map, OptionT.run_map]
    refine Both.map (Both.hook ?_)
    erw [e, e']
    refine told ⟨_, _, rfl, rfl, rfl, ⟨⟨mA, mB⟩, fun _ => agree, fun _ c => by omega⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      fun x m em => ?_, fun _ => nofun⟩
    simp only [Said.only, toOne] at em
    split_ifs at em
    cases em
    exact ⟨fun _ => nofun, fun _ => clear_of (keep went).inj (H.mono went.one.later.T) c⟩
  · rw [if_neg h2, if_neg h2]
    exact Both.pure (told ⟨_, _, rfl, rfl, rfl, ⟨⟨mA, mB⟩, fun _ => agree, fun _ c => by omega⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      fun _ _ => nofun, fun _ => nofun⟩)
end Stateless.Steps.Ops.Fix
