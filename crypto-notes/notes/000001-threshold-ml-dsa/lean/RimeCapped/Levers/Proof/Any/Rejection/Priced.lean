import RimeCapped.Levers.Proof.Any.Rejection.Facts
import RimeCapped.Levers.Proof.Rejection.Priced
/-! # From exact to ideal readings, at the charge that the state holds -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Real Common Levers.Row Hop Hop.Moment
open RimeCapped.Reject (moment_same moment_paid moment_paid_map renyi_of_within)
open Reject (signer_of)
open scoped ENNReal
variable {ρ : Row} {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G}

/-- The divergence of each reading is at most what the host charges for it. -/
structure Paid (κ : Choice) (L L' : Reads ρ) : Prop where
  index : renyi κ.a L.index L'.index ≤ ex (κ.a * (κ.e1 - 1))
  finer : ∀ k I, renyi κ.a (L.finer k I) (L'.finer k I) ≤ ex (κ.a * (2 ^ 22 * (κ.e1 - 1)))
  flag : ∀ I w c x, nu I c x ≤ ρ.level ρ.Z → renyi κ.a (L.flag I w c x) (L'.flag I w c x) ≤ ex (κ.flagCost ρ.M (nu I c x))
  release : ∀ I w c x, nu I c x ≤ ρ.level ρ.Z → renyi κ.a (L.release I w c x) (L'.release I w c x) ≤ ex (κ.releaseCost ρ.M (nu I c x))
/-- The steps of an engine of readings, on hidden values of one type. -/
def Reads.take (L : Reads ρ) : View ρ → Held ρ → PMF Pair := L.engine.take
def Reads.takeAll (L : Reads G.ρ) : List (Name G) → (Name G → View G.ρ) → (Name G → Held G.ρ) → PMF (Pair × (Name G → Held G.ρ)) :=
  L.engine.takeAll
def Reads.act (L : Reads G.ρ) (κ : Choice) (g : Seed → Out) (key : Key G) (t : Shared G) (a : Name G → Held G.ρ) {c : Core.Call G}
    (p : Plan G c) : PMF (c.Reply × Known G) := L.engine.act κ g key t a p
theorem Reads.takeAll_cons (L : Reads G.ρ) (n : Name G) (l V a) : L.takeAll (n :: l) V a =
    (L.take (V n) (a n)).bind fun y => (L.takeAll l (update V n .gone) (update a n 0)).map fun r => (y + r.1, r.2) := rfl
/-- The divergences of the nonces of a list add up. -/
theorem renyi_takeAll (ha : 1 < κ.a) {L L' : Reads G.ρ} (cost : Name G → ℝ) : ∀ (l : List (Name G)) (V a), l.Nodup →
    (∀ n ∈ l, ∀ h, renyi κ.a (L.take (V n) h) (L'.take (V n) h) ≤ ex (cost n)) →
    renyi κ.a (L.takeAll l V a) (L'.takeAll l V a) ≤ ex (l.map cost).sum
  | [], _, _, _, _ => (renyi_self ha _).le.trans ex_zero.ge
  | n :: l, V, a, nd, h => by
    rw [L.takeAll_cons, L'.takeAll_cons, List.map_cons, List.sum_cons, ex_add]
    refine (renyi_bind_le_mul ha _ _ fun y _ => (renyi_map ha ..).trans
      (renyi_takeAll ha cost l _ _ nd.of_cons fun m hm x => ?_)).trans (mul_le_mul_left (h n List.mem_cons_self _) _)
    rw [update_of_ne fun e : m = n => (List.nodup_cons.1 nd).1 (e ▸ hm)]
    exact h m (List.mem_cons_of_mem _ hm) x
theorem revealed_spent (n u aim I k r o) : (t.revealed g n u aim I k r o).spent = t.spent := by
  unfold Shared.revealed
  rcases t.log.aims n u aim with _ | z
  · rfl
  · simp only [Option.elim_some]; split_ifs <;> rfl
theorem act_paid (ha : 1 < κ.a) {L L' : Reads G.ρ} (H : Paid κ L L') (W : Wf key t) (a) {c : Core.Call G} (p : Plan G c)
    (V : p.Valid key t) : moment κ.a (L.act κ g key t a p) (L'.act κ g key t a p) (fun r => ex (t.spent - r.2.1.spent)) ≤ 1 := by
  have zero : ex (t.spent - t.spent) ≤ 1 := by rw [sub_self, ex_zero]
  have one {β : Type} (b : β) {w : β → ℝ≥0∞} (h : w b ≤ 1) : moment κ.a (.pure b) (.pure b) w ≤ 1 :=
    moment_same ha _ fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  have pay (v : ℝ) : ex (t.spent - (t.spent + v)) ≤ ex (-v) := by rw [sub_add_cancel_left]
  cases p with
  | calm | drop | refuse | answer => exact one _ zero
  | hash | unkept => exact moment_same ha _ fun r hr => by obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact zero
  | draw =>
    exact moment_paid ha ((renyi_map ha ..).trans H.index) _ fun b r hr => by
      obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact pay _
  | refine n how u e I => exact moment_paid_map ha ((renyi_map ha ..).trans (H.finer _ I)) _ fun _ => pay _
  | reveal =>
    refine moment_same ha _ fun r hr => ?_
    obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    rw [revealed_spent]; exact zero
  | flag n u T I y v =>
    obtain rfl : v.I = I := (W.aimed_self V.1).2 v V.2.1
    exact moment_paid_map ha ((renyi_map ha ..).trans (H.flag _ _ _ _ V.2.2.2)) _ fun _ => pay _
  | release n u T I =>
    refine moment_paid_map ha (renyi_takeAll ha (fun m => κ.releaseCost G.ρ.M (nu I T.val (key.rest m.1 T.S))) _ _ _ (members_nodup T)
      fun m hm h => ?_) _ fun _ => (pay _).trans_eq ?_
    · obtain ⟨a, b⟩ := mem_members.1 hm
      obtain ⟨u', -, -, e, -, s, -⟩ := W.release_view V m.1 a
      rw [b] at e
      rw [e]; exact H.release _ _ _ _ s
    · rw [members, List.map_map, sum_map_toList]; rfl
theorem value_paid (K : Keeps) (F : Levers.Fit G.ρ κ) {L L' : Reads G.ρ} (H : Paid κ L L') (B : Core.Player G)
    (φ : Forgery → Shared G → ℝ≥0∞) (h1 : ∀ o t, φ o t ≤ 1) : L.engine.value κ A g key φ B ≤
      L'.engine.value κ A g key (fun _ t => .ofReal (exp ((κ.R - 1) * t.spent))) B ^ (1 / ((κ.R - 1) * κ.a)) *
        L'.engine.value κ A g key φ B ^ (1 - 1 / κ.a0) := by
  obtain ⟨-, a2, R1, a0, -⟩ := F.orders
  have ha : 1 < κ.a := by linarith
  have e : (1 + 1 / (κ.R - 1)) / κ.a = 1 / κ.a0 := by
    have : κ.R - 1 ≠ 0 := by linarith
    rw [Choice.a0]; field_simp; ring
  have lt : 1 + 1 / (κ.R - 1) < κ.a := by
    rw [← div_lt_one (by linarith), e, div_lt_one (by linarith)]; exact a0
  have := ((Hop.Moment.renyi κ.a ha).2.2.2.2 _ _ (Known G) _ (fun c s => L.act κ g key s.1 s.2 (plan A key c s.1))
    (fun c s => L'.act κ g key s.1 s.2 (plan A key c s.1)) (·.1.spent) (fun s => Wf key s.1) (L'.engine.host_wf K)
    (fun c s hs => act_paid ha H hs _ _ (valid ..)) (fun o s => φ o s.1) B (.start g, fun _ => 0)
    (fun o s => h1 o s.1) Wf.start).1 (κ.R - 1) (by linarith) lt
  rw [e] at this
  simp only [show (Shared.start g : Shared G).spent = 0 from rfl, sub_zero] at this
  exact this

theorem priced_of (h : Readings) (h' : Prices) (K : Keeps) : Priced := fun G κ ℓ F A good g key accept acc B φ h1 => by
  have R := F.row.1
  have S := signer_of h R good
  have ha : 1 < κ.a := by linarith [R.orders.2.1]
  have e : 0 ≤ κ.e1 - 1 := sub_nonneg.2 (Reject.one_le_e1 R)
  have P := (h' G.ρ κ R).2 A good accept acc
  refine value_paid K R ⟨renyi_of_within ha e ?_, fun k I => renyi_of_within ha (by positivity) (S.finer 0 accept k I),
    fun I w c x l => (P I c x w l).1, fun I w c x l => (P I c x w l).2⟩ B φ h1
  rw [add_sub_cancel]; exact S.index 0 accept
end RimeCapped.Levers.Any.Teams
