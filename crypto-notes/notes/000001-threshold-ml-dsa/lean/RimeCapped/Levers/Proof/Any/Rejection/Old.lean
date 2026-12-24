import RimeCapped.Levers.Proof.Any.Rejection.OldBlind
/-! # The chance of an old challenge input, for teams -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Real Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open Reject.Old (Fresh Rare topMass)
open scoped ENNReal
namespace Old
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G} {accept : ℝ → PMF Bool}

/-- What is known of the law that an attempt holds. -/
def Knows (κ : Choice) (A : Mat) (accept : ℝ → PMF Bool) (u : Try G) (h : PMF (Held G.ρ)) : Prop :=
  (u.stage = .drawn → Fresh 0 accept A u.val.low h) ∧ (u.stage = .kept → ∀ v, u.kept = some v → Rare κ v.I h)
def Known (κ : Choice) (A : Mat) (accept : ℝ → PMF Bool) (att : Name G → Option (Try G)) (a : Name G → PMF (Held G.ρ)) : Prop :=
  ∀ n u, att n = some u → Knows κ A accept u (a n)
variable {att : Name G → Option (Try G)} {a a' : Name G → PMF (Held G.ρ)}
theorem Known.put {n : Name G} {u : Try G} (hu : Knows κ A accept u (a' n)) (ho : ∀ m v, m ≠ n → att m = some v → Knows κ A accept v (a' m)) :
    Known κ A accept (update att n (some u)) a' := fun m v hv => by
  by_cases e : m = n
  · subst e; rw [update_self] at hv; exact Option.some.inj hv ▸ hu
  · rw [update_of_ne e] at hv; exact ho m v e hv
theorem Known.both (k : Known κ A accept att a) {n : Name G} {u : Try G} {h} (hu : Knows κ A accept u h) :
    Known κ A accept (update att n (some u)) (update a n h) :=
  Known.put (by rwa [update_self]) fun m v e hv => by rw [update_of_ne e]; exact k m v hv
theorem knows_late {u : Try G} {h} (a : u.stage ≠ .drawn) (b : u.stage ≠ .kept) : Knows κ A accept u h := ⟨fun e => absurd e a, fun e => absurd e b⟩
theorem takeAll_other (E : Engine G.ρ) {m : Name G} : ∀ (l : List (Name G)) V a, m ∉ l → ∀ r ∈ (E.takeAll l V a).support, r.2 m = a m
  | [], _, _, _, r, hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; rfl
  | n :: l, V, a, hm, r, hr => by
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [List.mem_cons, not_or] at hm
    exact (takeAll_other E l _ _ hm.2 r' hr').trans (update_of_ne hm.1 ..)
theorem act_known (S : Reject.Signer G.ρ κ A) (hL : Levers.Fit G.ρ κ) (W : Wf key t) (k : Known κ A accept t.log.attempts a)
    {c : Core.Call G} {p : Plan G c} (v : p.Valid key t) :
    ∀ r ∈ ((blind A accept).act κ g key t a p).support, Known κ A accept r.2.1.log.attempts r.2.2 := by
  intro r hr
  cases p <;> simp only [Engine.act, PMF.mem_support_pure_iff, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  case calm => subst hr; exact k
  case hash => obtain ⟨_, -, rfl⟩ := hr; exact k
  case draw i s join =>
    obtain ⟨d, hd, keys, -, rfl⟩ := hr
    intro m u hu
    simp only [Shared.drawn, drawn_attempts, Option.map_eq_some_iff] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    have := k.both (n := t.next i) (u := ⟨s, none, .drawn, none, ⟨d.1, none, 0, 0, 0⟩⟩) (h := d.2)
      ⟨fun _ => Reject.Old.fresh_draw 0 accept d hd, fun e => nomatch e⟩ m u' hu'
    split_ifs <;> exact this
  case drop => subst hr; exact Known.put (knows_late nofun nofun) fun m u _ => k m u
  case refine n how u e I =>
    obtain ⟨⟨b, h⟩, hd, rfl⟩ := hr
    cases b
    · exact k.both (knows_late nofun nofun)
    · exact k.both ⟨nofun, fun _ w hw => Option.some.inj hw ▸ Reject.Old.rare_refine 0 accept S hL ((k n u v.1).1 v.2.1) I _ hd rfl⟩
  case unkept => obtain ⟨_, -, rfl⟩ := hr; exact k.both (knows_late nofun nofun)
  case reveal =>
    obtain ⟨_, -, _, -, rfl⟩ := hr
    dsimp only
    rw [(revealed_cases ..).1]; exact k.both (knows_late nofun nofun)
  case refuse => subst hr; exact k.both (knows_late nofun nofun)
  case flag => obtain ⟨_ | _, -, rfl⟩ := hr <;> exact k.both (knows_late nofun nofun)
  case answer => subst hr; exact Known.put (knows_late nofun nofun) fun m u _ => k m u
  case release n u T I =>
    obtain ⟨z, hz, rfl⟩ := hr
    refine Known.put (knows_late nofun nofun) fun m u' _ hu' => ?_
    by_cases c : m ∈ members T
    · obtain ⟨x, y⟩ := mem_members.1 c
      obtain ⟨u'', p, q, -⟩ := W.release_view v m.1 x
      rw [y, hu'] at p
      obtain rfl := Option.some.inj p
      rcases List.mem_pair.1 q with e | e <;> exact knows_late (by simp [e]) (by simp [e])
    · rw [takeAll_other _ _ _ _ c z hz]; exact k m u' hu'
/-- Each attempt that is shown pays C for the chance that its input is old. -/
theorem act_mean (W : Wf key t) (k : Known κ A accept t.log.attempts a) {C : ℝ≥0∞} (hC : G.ρ.G * (t.met.length * topMass G.ρ κ) ≤ C)
    {c : Core.Call G} {p : Plan G c} (v : p.Valid key t) :
    mean ((blind A accept).act κ g key t a p) (fun r => ind r.2.1.old + C * left r.2.1) ≤ ind t.old + C * left t := by
  by_cases s : Shows p
  swap
  · refine mean_le _ fun r hr => ?_
    obtain ⟨h1, -, h2⟩ := counts W v (Engine.leads _ _ p r hr)
    exact add_le_add (ind_mono (h2.resolve_left s)) (mul_le_mul_right (Nat.cast_le.2 h1) _)
  cases p <;> try exact s.elim
  rename_i n aim u w
  have st : u.stage = .kept := by
    by_contra e
    have := W.unkept n u v.1 (by simpa [e] using v.2.1)
    rw [v.2.2] at this; cases this
  let hit (x : Held G.ρ) := ∃ z ∈ t.log.aims n u aim, ∃ j, asked z w.I x.1 x.2 j ∈ t.met
  have rare : mean (a n) (fun x => ind (hit x)) ≤ C := by
    rcases hz : t.log.aims n u aim with _ | z
    · exact ((mean_ind_eq_zero ..).2 fun x _ ⟨_, m, _⟩ => by rw [hz] at m; cases m).le.trans zero_le
    · refine (mean_ind_mono _ fun x _ ⟨z', m, e⟩ => ?_).trans ((((k n u v.1).2 st w v.2.2).met (z.2.1.offsets z.2.2.2 (beta z.2.1.x)) z.2.2.1 t.met).trans hC)
      rw [hz] at m
      exact Option.some.inj m ▸ e
  have one : 1 ≤ left t := le_add_self.trans (left_revealed (g := g) W v.1 v.2.1 aim w.I 0 0 (0, 0))
  refine (mean_bind ..).le.trans ((mean_map (a n) ..).le.trans ?_)
  refine (mean_mono (g' := fun x => ind t.old + C * (left t - 1 : ℕ) + ind (hit x)) _ fun x _ => ?_).trans ?_
  · refine (mean_map ..).le.trans (mean_le _ fun o _ => ?_)
    rw [add_right_comm]
    exact add_le_add ((ind_mono (revealed_cases ..).2.2).trans (ind_or_le ..))
      (mul_le_mul_right (Nat.cast_le.2 (Nat.le_sub_one_of_lt (left_revealed W v.1 v.2.1 ..))) _)
  · rw [mean_add, mean_const, add_assoc]
    conv_rhs => rw [← Nat.sub_add_cancel one, Nat.cast_add, mul_add, Nat.cast_one, mul_one]
    gcongr
theorem blind_old (K : Keeps) (F : Fit G κ ℓ) (S : Reject.Signer G.ρ κ A) (B : Core.Player G) (n : ℕ) (hB : Law.Calls Core.Call.isHash B n) :
    (blind A accept).value κ A g key (fun _ t => ind t.old) B ≤
      (holders G * G.ρ.Qa : ℕ) * (G.ρ.G * ((n + G.ρ.G * (holders G * G.ρ.Qa) : ℕ) * topMass G.ρ κ)) := by
  have first : left (Shared.start g : Shared G) ≤ holders G * G.ρ.Qa := (card_filter_le ..).trans (card_names F).le
  have := mean_lawWith_le_calls (h := (blind A accept).host κ A g key) (δ := 0)
    (Ψ := fun s => ind s.1.old + G.ρ.G * ((n + G.ρ.G * (holders G * G.ρ.Qa) : ℕ) * topMass G.ρ κ) * left s.1)
    (Inv := fun m s => Wf key s.1 ∧ Known κ A accept s.1.log.attempts s.2 ∧ s.1.met.length + G.ρ.G * left s.1 + m ≤ n + G.ρ.G * (holders G * G.ρ.Qa))
    (fun c s m hm hs r hr => ⟨Engine.host_wf K _ c s hs.1 r hr, act_known S F.row.1 hs.1 hs.2.1 (valid ..) r hr, ?_⟩) (fun c s m _ hs => ?_) hB hB
    (s := (.start g, fun _ => (blind A accept).nil)) ⟨.start, fun _ _ h => (nomatch h), ?_⟩
  · refine (mean_mono _ fun r _ => le_self_add).trans (this.trans ?_)
    rw [mul_zero, add_zero, show (Shared.start g : Shared G).old = False from rfl, ind_neg not_false, zero_add, mul_comm]
    exact mul_le_mul_left (Nat.cast_le.2 first) _
  · have := (counts hs.1 (valid ..) (Engine.leads _ _ _ r hr)).2.1
    have := hs.2.2
    omega
  · rw [mul_zero, add_zero]
    exact act_mean hs.1 hs.2.1 (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.2 ((le_self_add.trans le_self_add).trans hs.2.2)) _) _) (valid ..)
  · show 0 + G.ρ.G * left (Shared.start g : Shared G) + n ≤ _
    have := Nat.mul_le_mul_left G.ρ.G first
    omega
end Old
theorem oldBound_of (h : Readings) (K : Keeps) (H : Hides) : OldBound := fun G κ ℓ F A good g key accept B n hB => by
  rw [H G κ A g key _ _ _ _ (Old.refines A accept)]
  refine (Old.blind_old K F (Reject.signer_of h F.row.1 good) B n hB).trans_eq ?_
  rw [oldTerm, topMass, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast G.ρ.G, ← ENNReal.ofReal_natCast (n + _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring
end RimeCapped.Levers.Any.Teams
