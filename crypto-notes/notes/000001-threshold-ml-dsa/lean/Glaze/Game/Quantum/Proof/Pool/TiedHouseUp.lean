import Glaze.Game.Quantum.Proof.Pool.TiedHouseBase
import Glaze.Game.Proof.Pool.Flat
/-! # The upper layer over both bases -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (BaseSt Low base lower flat coin sec toss oracle asking pooling completing part padCall tossHost secHost)
open Hybrid.Lay (Runs)
namespace House
variable (C : Finset (Party Γ.ρ)) (ν : (z : Z) → PMF (V z)) (K : Party Γ.ρ → Party Γ.ρ → B32)
  (tz : Tab (Two V (Mine₂.Ans (Γ := Γ)))) (th : Bytes → Option Out)
theorem runs_members {ok : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (h : ∀ l, Runs ok (fun _ => True) (f l)) :
    Runs ok (fun _ => True) (forMembers S d f) := Runs.each fun l => Runs.ite (fun _ => h l) fun _ => trivial
theorem runs_coin (y : CoinOp Γ ⊕ Rest Γ) (ok : y ≠ .inr (.inr (.inl .seen))) (s : CoinSt Γ) :
    Runs (· ≠ .inr (.inr (.inl .seen))) (fun _ => True) (coinLayer (R := Rest.Ans) C false y s) := by
  have pad (x : PadOp Γ) : Runs (· ≠ .inr (.inr (.inl .seen))) (fun _ => True) (padCall (Q := Rest Γ) (R := Rest.Ans) x) := And.intro nofun fun _ => trivial
  have part' (p id i n) : Runs (· ≠ .inr (.inr (.inl .seen))) (fun _ => True) (part (Q := Rest Γ) (R := Rest.Ans) C p id i n) :=
    Runs.map (runs_members fun _ => pad _)
  rcases y with (_ | _ | _ | ⟨i, id, n⟩ | ⟨i, id, lam⟩ | _) | y
  · exact Runs.map (Runs.sample _)
  · exact Runs.map (Runs.sample _)
  · exact Runs.map (pad _)
  · simp only [coinLayer]
    cases s.coins id
    · trivial
    · exact Runs.ite (fun _ => Runs.map (part' ..)) fun _ => trivial
  · simp only [coinLayer]
    cases s.coins id
    · trivial
    · exact Runs.ite (fun _ => Runs.map (Runs.each fun _ => part' ..)) fun _ => trivial
  · trivial
  · exact Runs.map (And.intro (fun e => ok (congrArg Sum.inr (Sum.inr.inj e))) fun _ => trivial)
abbrev LowL (V : Z → Type) (Γ : Setting) := CoinSt Γ × Tab (Ora₂.Ans (Γ := Γ)) × Tab (Full (Γ := Γ) V)
def lowL := under (baseL C ν K) (coinLayer (R := Rest.Ans) C false)
def Lowed (a : LowL V Γ) (b : CoinSt Γ × BaseSt Γ) : Prop := b.1 = a.1 ∧ Based K tz th a.2 b.2
variable {K tz th}
theorem low_step (y : CoinOp Γ ⊕ Rest Γ) (a b) (ok : y ≠ .inr (.inr (.inl .seen))) (e : Lowed K tz th a b) :
    Hybrid.Lay.Sim (lowL C ν K) (lower C true false false) (call y) a (call y) b fun r s r' t => r = r' ∧ Lowed K tz th s t := by
  obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
  obtain ⟨rfl, e⟩ : c' = c ∧ _ := e
  exact .under_left (.under_right ((Hybrid.Lay.Sim.run (fun x s t o i => base_step C ν x o i) (runs_coin C y ok c') e).mono
    fun _ _ _ _ m => ⟨congrArg Prod.fst m.1, (congrArg Prod.snd m.1).symm, m.2.2⟩))
/-- The program does not read the list of seen points. -/
abbrev Blind' (p : Low Γ α) : Prop := Runs (· ≠ .inr (.inr (.inl .seen))) (fun _ => True) p
theorem blind_coin (x) : Blind' (coin (Γ := Γ) x) := And.intro nofun fun _ => trivial
theorem blind_keyed (x) : Blind' (Hybrid.keyed (Γ := Γ) x) := And.intro nofun fun _ => trivial
theorem blind_toss (x) : Blind' (toss (Γ := Γ) x) := And.intro nofun fun _ => trivial
theorem blind_make (h x) : Blind' (sec (Γ := Γ) (.make h x)) := And.intro nofun fun _ => trivial
theorem blind_show (h) : Blind' (sec (Γ := Γ) (.show h)) := And.intro nofun fun _ => trivial
theorem blind_oracle (z) : Blind' (oracle (Γ := Γ) z) := by cases z <;> exact And.intro nofun fun _ => trivial
/-- The upper states differ in the complete lists alone. -/
def Off (u u' : Up Γ) : Prop := ∃ L, u' = { u with lists := L }
variable (K tz th) in
/-- Two steps of the upper layer give one answer. -/
def Par (p p' : Low Γ (α × Up Γ)) : Prop := ∀ a b, Lowed K tz th a b →
  Hybrid.Lay.Sim (lowL C ν K) (lower C true false false) p a p' b fun r s r' t => r.1 = r'.1 ∧ Off r.2 r'.2 ∧ Lowed K tz th s t
variable {C ν}
theorem Par.pure {x : α} {u u' : Up Γ} (o : Off u u') : Par C ν K tz th (pure (x, u)) (pure (x, u')) := fun _ _ e => .pure ⟨rfl, o, e⟩
theorem Par.seq {p : Low Γ β} {f f' : β → Low Γ (α × Up Γ)} (h : Blind' p) (c : ∀ v, Par C ν K tz th (f v) (f' v)) :
    Par C ν K tz th (p >>= f) (p >>= f') := fun _ _ e =>
  (Hybrid.Lay.Sim.run (low_step C ν) h e).seq fun v s _ t m => m.1 ▸ c v s t m.2.2
theorem Par.map {p : Low Γ β} {f f' : β → α × Up Γ} (h : Blind' p) (c : ∀ v, (f v).1 = (f' v).1 ∧ Off (f v).2 (f' v).2) :
    Par C ν K tz th (f <$> p) (f' <$> p) := fun _ _ e =>
  .map ((Hybrid.Lay.Sim.run (low_step C ν) h e).mono fun v _ _ _ m => m.1 ▸ ⟨(c v).1, (c v).2, m.2.2⟩)
theorem low_toss (x : TossOp Γ) (b : CoinSt Γ × BaseSt Γ) : lawWith (lower C true false false) (toss x) b =
    (tossHost false x b.2.2.2).map fun r => (r.1, b.1, b.2.1, b.2.2.1, r.2) := by
  simp only [toss, lawWith_call, lower, under, coinLayer, lawWith_map, base, PMF.map_comp]; rfl
theorem Par.ready {id sd ok ok'} {f f' : Unit → Low Γ (α × Up Γ)} (c : Par C ν K tz th (f ()) (f' ())) :
    Par C ν K tz th (toss (.ready id sd ok) >>= f) (toss (.ready id sd ok') >>= f') := fun a b e =>
  .left_pure (a := ()) (s' := a) (by
    simp only [toss, lawWith_call, lowL, baseL, under, coinLayer, lawWith_map, lowest, lawWith_pure, PMF.pure_map])
    (.right_pure (b := ()) (t' := b) (by rw [low_toss]; simp only [tossHost, Bool.false_eq_true, if_false, PMF.pure_map]) (c a b e))
/-- Under a host that keeps its state at these three calls, the last part of step 2 changes the lists alone. -/
theorem completing_off {σ : Type} {h : Host (CoinOp Γ ⊕ Rest Γ) (Two CoinOp.Ans Rest.Ans) σ} {t : σ}
    (seen : ∀ r ∈ (lawWith h (sec .seen) t).support, r.2 = t) (named : ∀ id, ∀ r ∈ (lawWith h (coin (.named id)) t).support, r.2 = t)
    (fix : ∀ id tr l n off, ∀ r ∈ (lawWith h (toss (.fix id tr l n off)) t).support, r.2 = t) (tr id p) (u : Up Γ) :
    ∀ r ∈ (lawWith h (completing C tr id p u) t).support, r.2 = t ∧ Off u r.1 := fun r hr => by
  obtain ⟨x, hx, h₁⟩ := mem_lawWith_seq.1 hr
  rw [seen _ hx] at h₁
  split_ifs at h₁
  · obtain ⟨y, hy, h₂⟩ := mem_lawWith_seq.1 h₁
    rw [named _ _ hy] at h₂
    obtain ⟨z, hz, h₃⟩ := mem_lawWith_seq.1 h₂
    rw [fix _ _ _ _ _ _ hz] at h₃
    rw [mem_lawWith_pure.1 h₃]; exact ⟨rfl, _, rfl⟩
  · rw [mem_lawWith_pure.1 h₁]; exact ⟨rfl, _, rfl⟩
theorem Par.completing {x : α} {tr id p} {u u' : Up Γ} (o : Off u u') :
    Par C ν K tz th ((x, ·) <$> completing C tr id p u) ((x, ·) <$> completing C tr id p u') := fun a b e => by
  have l := completing_off (C := C) (h := lowL C ν K) (t := a) (fun r hr => ?_) (fun id r hr => ?_) (fun id tr l n off r hr => ?_) tr id p u
  have l' := completing_off (C := C) (h := lower C true false false) (t := b) (fun r hr => ?_) (fun id r hr => ?_) (fun id tr l n off r hr => ?_) tr id p u'
  · refine .map ?_
    rw [← bind_pure (Hybrid.completing C tr id p u')]
    refine .right fun r' hr' => ?_
    unfold Hybrid.Lay.Sim
    rw [← PMF.bind_pure (lawWith _ (Hybrid.completing C tr id p u) a)]
    refine Cp.left fun r hr => Cp.pure ?_
    obtain ⟨e₁, L₁, e₂⟩ := l r hr; obtain ⟨e₃, L₂, e₄⟩ := l' r' hr'; obtain ⟨L, rfl⟩ := o
    exact ⟨rfl, ⟨L₂, by rw [e₂, e₄]⟩, by rw [e₁, e₃]; exact e⟩
  · simp only [sec, lawWith_call, lower, under, coinLayer, lawWith_map, base, secHost, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
  · simp only [coin, lawWith_call, lower, under, coinLayer, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
  · rw [low_toss] at hr
    simp only [tossHost, Bool.false_eq_true, false_and, if_false, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
  · simp only [sec, lawWith_call, lowL, baseL, under, coinLayer, lawWith_map, lowest, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
  · simp only [coin, lawWith_call, lowL, under, coinLayer, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
  · simp only [toss, lawWith_call, lowL, baseL, under, coinLayer, lawWith_map, lowest, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
theorem par_asking (Qa Qr i sent) (x : Ask Γ) {u u' : Up Γ} (o : Off u u') :
    Par C ν K tz th (asking C Qa Qr i sent x u) (asking C Qa Qr i sent x u') := by
  obtain ⟨L, rfl⟩ := o
  have same : Off u { u with lists := L } := ⟨L, rfl⟩
  cases x
  case join id S B =>
    simp only [asking]
    split_ifs
    · refine .seq (blind_coin _) fun v => ?_
      cases v
      · exact .pure same
      · exact .seq (Runs.each fun _ => runs_members fun _ => Runs.ite (fun _ => blind_keyed _) fun _ => Runs.map (blind_coin _)) fun _ => .pure ⟨L, rfl⟩
    · exact .pure same
  case toss id => simp only [asking]; exact .pure same
  case check id y =>
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [asking]
    generalize u.seats i _ = w
    rcases w with _ | p
    · exact .pure same
    · dsimp only
      split_ifs
      · cases sent l
        · exact .pure same
        · exact .seq (blind_oracle _) fun _ => .pure same
      · exact .pure same
  all_goals
    simp only [asking]
    generalize u.seats i _ = w
    rcases w with _ | p
    all_goals (try dsimp only)
    all_goals (try split_ifs)
    all_goals first
      | exact .pure same
      | exact .map (blind_oracle _) fun _ => ⟨rfl, same⟩
      | exact .map (blind_coin _) fun _ => ⟨rfl, same⟩
      | exact .seq (Runs.sample _) fun _ => .seq (blind_make ..) fun _ => .seq (blind_make ..) fun _ => .pure ⟨L, rfl⟩
      | exact .seq (blind_oracle _) fun _ => .seq (blind_coin _) fun _ => .pure (by split_ifs <;> exact ⟨L, rfl⟩)
theorem par_pooling (i tr id p) (x : In₂ Γ) {u u' : Up Γ} (o : Off u u') :
    Par C ν K tz th (pooling C i tr id p u x) (pooling C i tr id p u' x) := by
  obtain ⟨L, rfl⟩ := o
  have same : Off u { u with lists := L } := ⟨L, rfl⟩
  cases x <;> simp only [pooling]
  case pool2 =>
    split_ifs
    · exact .seq (blind_show _) fun _ => .completing ⟨L, rfl⟩
    · exact .completing same
  case pool3 =>
    refine .seq (runs_members fun _ => blind_oracle (.tossCommit ..)) fun _ => ?_
    split_ifs
    · exact .seq (blind_oracle _) fun _ => .seq (blind_oracle _) fun _ => .seq (blind_coin _) fun _ => .pure ⟨L, rfl⟩
    · exact .pure same
  case pool4 =>
    split_ifs
    · exact .map (blind_show _) fun _ => ⟨rfl, L, rfl⟩
    · exact .pure same
  case pool5 =>
    refine .seq (runs_members fun _ => blind_oracle (.checkCommit ..)) fun _ => ?_
    split_ifs
    · exact .seq (blind_oracle _) fun _ => .seq (Runs.each fun _ => blind_oracle (.weights ..)) fun _ => .seq (blind_oracle _) fun _ =>
        .seq (runs_members fun _ => blind_keyed _) fun _ => .seq (blind_make ..) fun _ => .pure ⟨L, rfl⟩
    · exact .pure same
  case pool6 =>
    split_ifs
    · exact .map (blind_show _) fun _ => ⟨rfl, L, rfl⟩
    · exact .pure same
  case pool7 =>
    refine .seq (runs_members fun _ => blind_oracle (.shareCommit ..)) fun _ => ?_
    split_ifs
    · exact .seq (blind_coin _) fun _ => .ready (.pure ⟨L, rfl⟩)
    · exact .pure ⟨L, rfl⟩
    · exact .pure same
  all_goals exact .pure same
theorem par_upper (Qa Qr) (x : Mid Γ) {u u' : Up Γ} (o : Off u u') : Par C ν K tz th (upper C Qa Qr x u) (upper C Qa Qr x u') := by
  cases x
  case ask i sent x =>
    simp only [upper]
    split_ifs
    exacts [.pure o, par_asking Qa Qr i sent x o]
  all_goals obtain ⟨L, rfl⟩ := o
  case pool i tr id x =>
    simp only [upper]
    split_ifs
    · exact .pure ⟨L, rfl⟩
    · cases u.seats i id
      exacts [.pure ⟨L, rfl⟩, par_pooling i _ id _ x ⟨L, rfl⟩]
  case ideal c x =>
    simp only [upper]
    split_ifs
    · split
      exacts [.map (blind_coin _) fun _ => ⟨rfl, L, rfl⟩, .map (blind_coin _) fun _ => ⟨rfl, L, rfl⟩, .map (Runs.sample _) fun _ => ⟨rfl, L, rfl⟩]
    · exact .pure ⟨L, rfl⟩
  all_goals first
    | exact .pure ⟨L, rfl⟩
    | exact .map (blind_keyed _) fun _ => ⟨rfl, L, rfl⟩
    | exact .map (blind_oracle _) fun _ => ⟨rfl, L, rfl⟩
end House
end Glaze.Game.Quantum.Pool
