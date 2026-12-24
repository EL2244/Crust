import Nunatak.Engine.Proof.Slips.KeyApart
import Nunatak.Engine.Proof.Hosts.Settles
import Nunatak.Engine.Proof.Bound.RunKeep
import Nunatak.Engine.Proof.Bound.Calls
import Nunatak.Engine.Proof.Bound.Answers
/-! # Parts under private tables: the host's tables

Under the host with private tables, the MAC of a dealer's part for the signer in role `E₁` or `E₂` lies in the private table
of the seed that the signer shares with the dealer. This file says which calls change the entries of these MACs, and that a
call's answer stays in its table. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Slips
open scoped ENNReal

section Host
variable {F : Field₂} {M : EtaMac} (Hid : Party → Prop) (kn : Place → Seed F M)
/-- A call of the host that is a MAC on a dealer's part. -/
def isPartMacK : KCall F M → Bool
  | .mac _ (.one _) => true | .mac _ (.two _) => true | _ => false
/-- A call of the engine's oracles that is a MAC on a dealer's part. -/
def isPartMac : Call F M → Bool
  | .mac _ (.one _) => true | .mac _ (.two _) => true | _ => false
/-- A call of the host other than a MAC on a dealer's part. -/
def NoPartMacK (x : KCall F M) : Prop := isPartMacK x = false
/-- A call of the engine's oracles other than a MAC on a dealer's part. -/
def NoPartMac (y : Call F M) : Prop := isPartMac y = false

/-- A MAC point of a dealer's part in a private table. -/
def PartPt : Call F M → Prop
  | .mac _ (.one _) => True | .mac _ (.two _) => True | _ => False

theorem noPart_partPt {n : Place} {m : MacIn F M} (h : NoPartMacK (KCall.mac n m)) (h' : PartPt (Call.mac (0 : B32) m)) :
    False := by
  cases m <;> simp [NoPartMacK, isPartMacK, PartPt] at h h'

theorem apart_keeps_partPt {α : Type} {q : Prog (KCall F M) (KReply F M) α} (hq : AllCalls NoPartMacK q) (t : PSt F M) :
    ∀ r ∈ (lawWith (apart Hid kn) q t).support, ∀ g y, PartPt y → r.2.priv g y = t.priv g y := by
  induction q generalizing t with
  | ret a => intro r hr g y _; rw [mem_lawWith_pure.1 hr]
  | draw l k ih =>
    intro r hr g y hy
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hq b) t r hb g y hy
  | ask x k ih =>
    intro r hr g y hy
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine (ih u.1 (hq.2 u.1) u.2 r hb g y hy).trans ?_
    cases x with
    | pub z =>
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; rfl
    | seed n own =>
      simp only [apart] at hu
      split_ifs at hu
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        simp only [PSt.read]; split_ifs <;> rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]
    | dig n s d =>
      simp only [apart] at hu
      split_ifs at hu
      · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        dsimp only
        by_cases hg : g = (n, grp 0)
        · subst hg
          simp only [update_self]
          rw [(mem_ro _ hw).1, update_of_ne]
          rintro rfl; exact hy
        · rw [update_of_ne hg]
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]
    | mac n m =>
      simp only [apart] at hu
      split_ifs at hu
      · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        dsimp only
        by_cases hg : g = (n, grp (macSlot m))
        · subst hg
          simp only [update_self]
          rw [(mem_ro _ hw).1, update_of_ne]
          rintro rfl
          exact noPart_partPt hq.1 hy
        · rw [update_of_ne hg]
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]

theorem apart_names_grow {α : Type} (q : Prog (KCall F M) (KReply F M) α) (t : PSt F M) :
    ∀ r ∈ (lawWith (apart Hid kn) q t).support, ∀ g ∈ t.names, g ∈ r.2.names := by
  induction q generalizing t with
  | ret a => intro r hr g hg; rw [mem_lawWith_pure.1 hr]; exact hg
  | draw l k ih =>
    intro r hr g hg
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b t r hb g hg
  | ask x k ih =>
    intro r hr g hg
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih u.1 u.2 r hb g ?_
    rcases apart_grows Hid kn x t u hu with ⟨e, -⟩ | ⟨g', -, -, e, -⟩
    · rw [e]; exact hg
    · rw [e]; exact List.mem_append_left _ hg

theorem apart_priv_keep_some {α : Type} (q : Prog (KCall F M) (KReply F M) α) (t : PSt F M) :
    ∀ r ∈ (lawWith (apart Hid kn) q t).support, ∀ g y v, t.priv g y = some v → r.2.priv g y = some v := by
  induction q generalizing t with
  | ret a => intro r hr g y v h; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih =>
    intro r hr g y v h
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b t r hb g y v h
  | ask x k ih =>
    intro r hr g y v h
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih u.1 u.2 r hb g y v ?_
    cases x with
    | pub z => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; exact h
    | seed n own =>
      simp only [apart] at hu
      split_ifs at hu
      · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        simp only [PSt.read]; split_ifs <;> exact h
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact h
    | dig n s d =>
      simp only [apart] at hu
      split_ifs at hu
      · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        dsimp only
        by_cases hg : g = (n, grp 0)
        · subst hg
          simp only [update_self]
          obtain ⟨e1, e2⟩ := mem_ro _ hw
          rw [e1]
          by_cases hy : y = .digest 0 s d
          · subst hy; simp only [update_self]; rw [e2 _ h]
          · rw [update_of_ne hy]; exact h
        · rw [update_of_ne hg]; exact h
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact h
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; exact h
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact h
    | mac n m =>
      simp only [apart] at hu
      split_ifs at hu
      · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        dsimp only
        by_cases hg : g = (n, grp (macSlot m))
        · subst hg
          simp only [update_self]
          obtain ⟨e1, e2⟩ := mem_ro _ hw
          rw [e1]
          by_cases hy : y = .mac 0 m
          · subst hy; simp only [update_self]; rw [e2 _ h]
          · rw [update_of_ne hy]; exact h
        · rw [update_of_ne hg]; exact h
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact h
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; exact h
      · rw [(PMF.mem_support_pure_iff _ _).1 hu]; exact h

/-- A MAC call's answer is in its private table at the end, if its place was hidden and listed at the start. -/
def PrivHas (t₀ t : PSt F M) : (Σ x : KCall F M, KReply F M x) → Prop
  | ⟨.mac n m, v⟩ => Hid n.1 → (n, grp (macSlot m)) ∈ t₀.names → t.priv (n, grp (macSlot m)) (.mac 0 m) = some v
  | _ => True

theorem apart_answers {α : Type} {g : α → List (Σ x : KCall F M, KReply F M x)} {m : List (Σ x : KCall F M, KReply F M x)}
    {q : Prog (KCall F M) (KReply F M) α} (hq : AnswersFrom g m q) (t₀ t : PSt F M) (h₀ : ∀ g' ∈ t₀.names, g' ∈ t.names)
    (hm : ∀ e ∈ m, PrivHas Hid t₀ t e) :
    ∀ r ∈ (lawWith (apart Hid kn) q t).support, ∀ e ∈ g r.1, PrivHas Hid t₀ r.2 e := by
  induction q generalizing m t with
  | ret a =>
    intro r hr e he
    obtain rfl := mem_lawWith_pure.1 hr
    exact hm e (hq e he)
  | draw l k ih =>
    intro r hr e he
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hq b) t h₀ hm r hb e he
  | ask x k ih =>
    intro r hr e he
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hgrow : ∀ g' ∈ t.names, g' ∈ u.2.names := fun g' hg' => by
      rcases apart_grows Hid kn x t u hu with ⟨e, -⟩ | ⟨g'', -, -, e, -⟩
      · rw [e]; exact hg'
      · rw [e]; exact List.mem_append_left _ hg'
    have hkeep : ∀ g' y v, t.priv g' y = some v → u.2.priv g' y = some v := fun g' y v h =>
      apart_priv_keep_some Hid kn (call x) t u (by rw [lawWith_call]; exact hu) g' y v h
    refine ih u.1 (hq u.1) u.2 (fun g' hg' => hgrow g' (h₀ g' hg')) (fun e' he' => ?_) r hb e he
    rcases List.mem_cons.1 he' with rfl | he'
    · cases x with
      | mac n mm =>
        intro hH hL
        simp only [apart, if_pos hH, if_pos (h₀ _ hL)] at hu
        obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        simp only [update_self]
        rw [(mem_ro _ hw).1]; simp
      | _ => trivial
    · obtain ⟨x', v'⟩ := e'
      cases x' with
      | mac n mm => exact fun hH hL => hkeep _ _ _ (hm _ he' hH hL)
      | _ => trivial

/-- On every path, each MAC on a dealer's part that `q` calls, with its answer, is listed by `g` for the result or is in `made`. -/
def Covered {Z α : Type} {V : Z → Type} (sel : Z → Bool) (g : α → List (Σ x, V x)) :
    List (Σ x, V x) → Prog Z V α → Prop
  | made, .ret a => ∀ e ∈ made, e ∈ g a
  | made, .draw _ k => ∀ b, Covered sel g made (k b)
  | made, .ask x k => ∀ v, Covered sel g (if sel x then ⟨x, v⟩ :: made else made) (k v)

section CoveredGen
variable {Z α β : Type} {V : Z → Type} {sel : Z → Bool}
theorem Covered.mono {g : α → List (Σ x, V x)} {p : Prog Z V α} {m m' : List (Σ x, V x)} (h : Covered sel g m p)
    (hm : ∀ e ∈ m', e ∈ m) : Covered sel g m' p := by
  induction p generalizing m m' with
  | ret a => exact fun e he => h e (hm e he)
  | draw l k ih => exact fun b => ih b (h b) hm
  | ask z k ih =>
    intro v
    refine ih v (h v) fun e he => ?_
    split_ifs at he ⊢
    · rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm e he)
    · exact hm e he
theorem covered_bind_none {m} {g : β → List (Σ x, V x)} {p : Prog Z V α} {f : α → Prog Z V β}
    (hp : AllCalls (fun x => sel x = false) p) (hf : ∀ a, Covered sel g m (f a)) : Covered sel g m (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih =>
    intro v
    have e := hp.1
    show Covered sel g (if sel z = true then _ else m) _
    rw [e]
    exact ih v (hp.2 v)
theorem covered_call_bind {m} {g : β → List (Σ x, V x)} (z : Z) {f : V z → Prog Z V β}
    (hf : ∀ v, Covered sel g (if sel z then ⟨z, v⟩ :: m else m) (f v)) : Covered sel g m (call z >>= f) := hf
theorem covered_call_no {m} {g : β → List (Σ x, V x)} {z : Z} {f : V z → Prog Z V β} (hz : sel z = false)
    (hf : ∀ v, Covered sel g m (f v)) : Covered sel g m (call z >>= f) := fun v => by
  show Covered sel g (if sel z = true then _ else m) _
  rw [hz]; exact hf v
theorem covered_call_yes {m} {g : β → List (Σ x, V x)} {z : Z} {f : V z → Prog Z V β} (hz : sel z = true)
    (hf : ∀ v, Covered sel g (⟨z, v⟩ :: m) (f v)) : Covered sel g m (call z >>= f) := fun v => by
  show Covered sel g (if sel z = true then _ else m) _
  rw [hz]; exact hf v
end CoveredGen

theorem apart_covered {α : Type} {g : α → List (Σ x : KCall F M, KReply F M x)} {m : List (Σ x : KCall F M, KReply F M x)}
    {q : Prog (KCall F M) (KReply F M) α} (hq : Covered isPartMacK g m q) (t : PSt F M) :
    ∀ r ∈ (lawWith (apart Hid kn) q t).support, (∀ e ∈ m, e ∈ g r.1) ∧
      ∀ g₀ y, PartPt y → r.2.priv g₀ y ≠ t.priv g₀ y → ∃ n mm v, (⟨KCall.mac n mm, v⟩ : Σ x, KReply F M x) ∈ g r.1 ∧
        g₀ = (n, grp (macSlot mm)) ∧ y = Call.mac 0 mm := by
  induction q generalizing m t with
  | ret a =>
    intro r hr
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨hq, fun g₀ y _ h => absurd rfl h⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hq b) t r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨h1, h2⟩ := ih u.1 (hq u.1) u.2 r hb
    refine ⟨fun e he => h1 e (by split_ifs <;> simp [he]), fun g₀ y hy hne => ?_⟩
    by_cases hc : r.2.priv g₀ y = u.2.priv g₀ y
    · rw [hc] at hne
      have step : u.2.priv g₀ y ≠ t.priv g₀ y := hne
      cases x with
      | mac n mm =>
        simp only [apart] at hu
        split_ifs at hu with hH hL
        · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
          dsimp only at step ⊢
          by_cases hg : g₀ = (n, grp (macSlot mm))
          · subst hg
            by_cases hyy : y = .mac 0 mm
            · subst hyy
              have hsel : isPartMacK (KCall.mac n mm) = true := by
                clear step h1 h2 hw hu hb hr ih hq
                cases mm <;> first | rfl | exact hy.elim
              refine ⟨n, mm, w.1, h1 _ ?_, rfl, rfl⟩
              rw [if_pos hsel]; exact List.mem_cons_self
            · simp only [update_self] at step
              rw [(mem_ro _ hw).1, update_of_ne hyy] at step
              exact absurd rfl step
          · simp only [update_of_ne hg] at step; exact absurd rfl step
        · rw [(PMF.mem_support_pure_iff _ _).1 hu] at step; exact absurd rfl step
        · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; exact absurd rfl step
        · rw [(PMF.mem_support_pure_iff _ _).1 hu] at step; exact absurd rfl step
      | pub z =>
        exact absurd (apart_keeps_partPt Hid kn (q := call (KCall.pub z)) (allCalls_call rfl) t u
          (by rw [lawWith_call]; exact hu) g₀ y hy) step
      | seed n own =>
        exact absurd (apart_keeps_partPt Hid kn (q := call (KCall.seed n own)) (allCalls_call rfl) t u
          (by rw [lawWith_call]; exact hu) g₀ y hy) step
      | dig n s d =>
        exact absurd (apart_keeps_partPt Hid kn (q := call (KCall.dig n s d)) (allCalls_call rfl) t u
          (by rw [lawWith_call]; exact hu) g₀ y hy) step
    · exact h2 g₀ y hy hc
end Host

section Dealer
variable {F : Field₂} {M : EtaMac}
theorem dealer_covered (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) (keyA keyB : ModPair) :
    Covered isPartMac (dealerMacs seedA seedB s) [] (dealer A rq s seedA seedB keyA keyB) := by
  dsimp only [dealer, ask']
  repeat' (first
    | refine covered_call_no rfl fun _ => ?_
    | refine covered_call_yes rfl fun _ => ?_
    | refine covered_bind_none ?_ fun _ => ?_
    | split)
  all_goals try (try dsimp only [proveFS, weightsOf, ask']
                 repeat' (first
                   | exact allCalls_pure _
                   | exact allCalls_call rfl
                   | refine allCalls_bind ?_ fun _ => ?_
                   | split)
                 done)
  all_goals
    intro e he
    rcases he with _ | ⟨_, he⟩
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases he with _ | ⟨_, he⟩
      · exact List.mem_cons_self
      · cases he
end Dealer

section Lift
variable {F : Field₂} {M : EtaMac}
/-- A call of the engine's oracles by an honest party of the batch `sd`, as the hook with labels passes it to the host. -/
def liftK (sd : Sid) : (Σ y : Call F M, Call.Reply F M y) → (Σ x : KCall F M, KReply F M x)
  | ⟨.digest k s d, v⟩ => ⟨.dig (dec k, sd) s d, v⟩
  | ⟨.mac k m, v⟩ => ⟨.mac (dec k, sd) m, v⟩
  | ⟨.sid rq, v⟩ => ⟨.pub (.sid rq), v⟩
  | ⟨.coin s gs cs, v⟩ => ⟨.pub (.coin s gs cs), v⟩
  | ⟨.weights w, v⟩ => ⟨.pub (.weights w), v⟩

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (sk : Pair)
  (piece : Party → ModPair)

theorem run_answers_lift {α : Type} {g : α → List (Σ y : Call F M, Call.Reply F M y)} {m : List (Σ y : Call F M, Call.Reply F M y)}
    {p : Ask F M α} (hp : AnswersFrom g m p) (s : Protocol.State M × Sid) :
    AnswersFrom (fun r => (g r.1).map (liftK s.2)) (m.map (liftK s.2)) ((labelled H E c a sk piece false).run p s) := by
  unfold Hook.run
  induction p generalizing m with
  | ret x =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact List.mem_map_of_mem (hp e' he')
  | draw l k ih => exact fun b => ih b (hp b)
  | ask y k ih =>
    cases y <;> exact fun v => ih v (hp v)

theorem run_covered_lift {α : Type} {g : α → List (Σ y : Call F M, Call.Reply F M y)} {m : List (Σ y : Call F M, Call.Reply F M y)}
    {p : Ask F M α} (hp : Covered isPartMac g m p) (s : Protocol.State M × Sid) :
    Covered isPartMacK (fun r => (g r.1).map (liftK s.2)) (m.map (liftK s.2))
      ((labelled H E c a sk piece false).run p s) := by
  unfold Hook.run
  induction p generalizing m with
  | ret x =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact List.mem_map_of_mem (hp e' he')
  | draw l k ih => exact fun b => ih b (hp b)
  | ask y k ih =>
    cases y with
    | mac k' mm => cases mm <;> exact fun v => ih v (hp v)
    | _ => exact fun v => ih v (hp v)

theorem labelled_calls : HookCallsD (labelled H E c a sk piece false) (NoPartMacK (F := F) (M := M)) NoPartMac where
  ora q hq s := by
    cases q with
    | mac k m =>
      cases m
      all_goals first
        | exact allCalls_map (allCalls_call rfl)
        | exact absurd hq (by simp [NoPartMac, isPartMac])
    | _ => exact allCalls_map (allCalls_call rfl)
  src p rq sd s := allCalls_map (allCalls_call rfl)
  sign x s := allCalls_map (allCalls_via _ (fun e => Empty.elim e) _)
  settle seed rq sd z s := allCalls_pure _

theorem inputsD_noPartMac : InputsD (NoPartMac (F := F) (M := M)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- **Asks other than the dealer's answer and a part** make no MAC on a dealer's part. -/
theorem step_noPartMac (x : FAsk F M (Wp H E)) (hd : ∀ rq t₁ t₂, x ≠ Sum.inr (RAsk.deal rq t₁ t₂))
    (hp : ∀ i y mac, x ≠ Sum.inr (RAsk.part i y mac)) (u : RState F M × Protocol.State M × Sid) :
    AllCalls NoPartMacK (labelledEngine H E c a sk piece x u) := by
  obtain ⟨z, s⟩ := u
  unfold labelledEngine
  rcases x with (e | q) | x
  · exact e.elim
  · show AllCalls _ ((labelled H E c a sk piece true).ora (.inr q) s >>= _)
    refine allCalls_bind ?_ fun _ => ?_
    · cases q <;> exact allCalls_map (allCalls_call rfl)
    · split; exact allCalls_pure _
  · by_cases hx : FAsk.plainAsk (Sum.inr x : FAsk F M (Wp H E)) = true
    · exact engine_callsD _ a.2 c piece (labelled_calls H E c a sk piece) inputsD_noPartMac x hx
        (fun i y mac e => hp i y mac (by rw [e])) z s
    · cases x
      case deal rq t₁ t₂ => exact absurd rfl (hd rq t₁ t₂)
      case start plan =>
        simp only [engine]
        repeat' (first
          | exact allCalls_pure _
          | exact allCalls_sample _
          | refine allCalls_bind ?_ fun _ => ?_
          | split)
      case join plan n₁ =>
        simp only [engine]
        repeat' (first
          | exact allCalls_pure _
          | exact allCalls_sample _
          | exact allCalls_map (allCalls_call rfl)
          | exact seedsZ_callsD _ c (labelled_calls H E c a sk piece) _ _ _ _
          | refine allCalls_bind ?_ fun _ => ?_
          | split)
      case adopt i n₂ =>
        simp only [engine]
        repeat' (first
          | exact allCalls_pure _
          | exact allCalls_sample _
          | exact allCalls_map (allCalls_call rfl)
          | exact seedsZ_callsD _ c (labelled_calls H E c a sk piece) _ _ _ _
          | refine allCalls_bind ?_ fun _ => ?_
          | split)
      all_goals simp [FAsk.plainAsk] at hx
end Lift

section Seeds
variable {F : Field₂} {M : EtaMac} (Hid : Party → Prop) (kn : Place → Seed F M)
/-- A read of a seed gets a labelled seed, and a read at the seed's own name leaves the place and group listed if hidden. -/
def SeedOk (t : PSt F M) : (Σ x : KCall F M, KReply F M x) → Prop
  | ⟨.seed n own, w⟩ => (∃ v, w = lab n.1 v) ∧ ∀ g, own = some g → Hid n.1 → (n, g) ∈ t.names
  | _ => True

theorem apart_seeds_ok {α : Type} {g : α → List (Σ x : KCall F M, KReply F M x)} {m : List (Σ x : KCall F M, KReply F M x)}
    {q : Prog (KCall F M) (KReply F M) α} (hq : AnswersFrom g m q) (t : PSt F M) (hm : ∀ e ∈ m, SeedOk Hid t e) :
    ∀ r ∈ (lawWith (apart Hid kn) q t).support, ∀ e ∈ g r.1, SeedOk Hid r.2 e := by
  induction q generalizing m t with
  | ret a =>
    intro r hr e he
    obtain rfl := mem_lawWith_pure.1 hr
    exact hm e (hq e he)
  | draw l k ih =>
    intro r hr e he
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hq b) t hm r hb e he
  | ask x k ih =>
    intro r hr e he
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hgrow : ∀ g' ∈ t.names, g' ∈ u.2.names := fun g' hg' =>
      apart_names_grow Hid kn (call x) t u (by rw [lawWith_call]; exact hu) g' hg'
    refine ih u.1 (hq u.1) u.2 (fun e' he' => ?_) r hb e he
    rcases List.mem_cons.1 he' with rfl | he'
    · cases x with
      | seed n own =>
        simp only [apart] at hu
        split_ifs at hu with hH
        · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
          refine ⟨⟨v, rfl⟩, fun g' e hH' => ?_⟩
          subst e
          simp only [PSt.read, Option.isSome_some, Option.getD_some, true_and]
          split_ifs with h
          all_goals first
            | exact List.mem_append_right _ (List.mem_singleton_self _)
            | exact not_not.1 h
            | exact h
        · rw [(PMF.mem_support_pure_iff _ _).1 hu]
          exact ⟨⟨_, rfl⟩, fun g' _ h => absurd h hH⟩
      | _ => trivial
    · obtain ⟨x', w'⟩ := e'
      cases x' with
      | seed n own => exact ⟨(hm _ he').1, fun g' e h => hgrow _ ((hm _ he').2 g' e h)⟩
      | _ => trivial
end Seeds

section Fetch
theorem leaves_mono' {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (hP : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact hP a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat)
  (sk : Pair) (piece : Party → ModPair)

theorem foldlM_sid {γ : Type} (l : List γ) (step : List (Sid × Seed F M) × (Protocol.State M × Sid) → γ →
      Prog (KCall F M) (KReply F M) (List (Sid × Seed F M) × (Protocol.State M × Sid)))
    (hs : ∀ acc x, Leaves (fun r => r.2.2 = acc.2.2) (step acc x)) (acc : List (Sid × Seed F M) × (Protocol.State M × Sid)) :
    Leaves (fun r => r.2.2 = acc.2.2) (l.foldlM step acc) := by
  induction l generalizing acc with
  | nil => exact leaves_pure_of rfl
  | cons x l ih => exact leaves_bind_with (hs acc x) fun b hb => leaves_mono' (ih b) fun r hr => hr.trans hb

theorem fetch_sid (p : Party) (rq : Request) (sd : Sid) (s : Protocol.State M × Sid) :
    Leaves (fun r => r.2.2 = sd) ((labelled (F := F) (M := M) H E c a sk piece false).fetch p rq sd s) := by
  unfold Hook.fetch
  refine leaves_bind_with (P' := fun r => r.2.2 = sd) (leaves_map_of fun _ => by simp [labelled]) fun x hx => ?_
  rcases x with ⟨here, s₁⟩
  dsimp only at hx ⊢
  refine leaves_bind_with (foldlM_sid _ _ (fun acc o => ?_) _) fun y hy => ?_
  · exact leaves_bind_with (P' := fun r => r.2.2 = acc.2.2) (leaves_map_of fun _ => by simp [labelled]) fun w hw =>
      leaves_pure_of hw
  · rcases y with ⟨olds, s₂⟩
    exact leaves_pure_of (hy.trans hx)

theorem seedsZ_sid (rq : Request) (sd : Sid) (z : RState F M) (s : Protocol.State M × Sid) :
    Leaves (fun r => r.2.2.2 = sd) ((labelled (F := F) (M := M) H E c a sk piece false).seedsZ c rq sd z s) := by
  unfold Hook.seedsZ Hook.seeds
  refine leaves_bind_with (P' := fun r => r.2.2 = sd) ?_ fun x hx => leaves_pure_of hx
  refine leaves_bind_with (fetch_sid H E c a sk piece _ rq sd s) fun x₀ _ => ?_
  rcases x₀ with ⟨s0, t0⟩
  refine leaves_bind_with (fetch_sid H E c a sk piece _ rq sd _) fun x₁ _ => ?_
  rcases x₁ with ⟨s1, t1⟩
  refine leaves_bind_with (fetch_sid H E c a sk piece _ rq sd _) fun x₂ h₂ => ?_
  rcases x₂ with ⟨s2, t2⟩
  exact leaves_pure_of h₂

/-- The pair of a read of the seed of party `p`'s lacking key at the request's own name, with the seed that the read gives at
that name. -/
def ownRead (p : Party) (rq : Request) (sd : Sid) (v : Seed F M) : Σ x : KCall F M, KReply F M x :=
  ⟨.seed (p, sd) (some (grpOf p rq)), v⟩

theorem fetch_answers (p : Party) (rq : Request) (sd : Sid) (s : Protocol.State M × Sid)
    (m : List (Σ x : KCall F M, KReply F M x)) :
    AnswersFrom (fun r => [ownRead p rq sd (r.1 sd)]) m ((labelled (F := F) (M := M) H E c a sk piece false).fetch p rq sd s) := by
  unfold Hook.fetch
  intro here
  show AnswersFrom _ _ (List.foldlM _ _ _ >>= _)
  refine answersFrom_bind_sup fun y m' hm => ?_
  rcases y with ⟨olds, s₂⟩
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  simp only [ownRead, if_pos rfl]
  exact hm _ List.mem_cons_self

theorem seedsZ_answers (rq : Request) (sd : Sid) (z : RState F M) (s : Protocol.State M × Sid)
    (m : List (Σ x : KCall F M, KReply F M x)) :
    AnswersFrom (fun r => (List.finRange 3).map fun K => ownRead (rq.plan.roles (lacking K)) rq sd (r.1 K sd)) m
      ((labelled (F := F) (M := M) H E c a sk piece false).seedsZ c rq sd z s) := by
  unfold Hook.seedsZ Hook.seeds
  refine answersFrom_bind_comp (g₁ := fun r => (List.finRange 3).map fun K =>
    ownRead (rq.plan.roles (lacking K)) rq sd (r.1 K sd)) ?_ fun b m' h₁ _ => ?_
  · refine answersFrom_bind_comp (fetch_answers H E c a sk piece _ rq sd s m) fun b₀ m₀ h₀ _ => ?_
    rcases b₀ with ⟨s0, t0⟩
    refine answersFrom_bind_comp (fetch_answers H E c a sk piece _ rq sd t0 m₀) fun b₁ m₁ h₁ hm₁ => ?_
    rcases b₁ with ⟨s1, t1⟩
    refine answersFrom_bind_comp (fetch_answers H E c a sk piece _ rq sd t1 m₁) fun b₂ m₂ h₂ hm₂ => ?_
    rcases b₂ with ⟨s2, t2⟩
    intro e he
    simp only [List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨K, rfl⟩ := he
    fin_cases K
    · exact hm₂ _ (hm₁ _ (h₀ _ List.mem_cons_self))
    · exact hm₂ _ (h₁ _ List.mem_cons_self)
    · exact h₂ _ List.mem_cons_self
  · rcases b with ⟨seed, s'⟩
    exact h₁
end Fetch

section SeedsZ
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat)
  (sk : Pair) (piece : Party → ModPair) (Hid : Party → Prop) (kn : Place → Seed F M)

/-- **A read of the seeds under the host with private tables**: the hook's name is the request's, each seed at that name is
labelled with its party, each hidden place read there is listed, and no MAC entry of a part changes. -/
theorem seedsZ_apart (rq : Request) (sd : Sid) (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M) :
    ∀ res ∈ (lawWith (apart Hid kn) ((labelled (F := F) (M := M) H E c a sk piece false).seedsZ c rq sd z s) t).support,
      res.1.2.2.2 = sd ∧ res.1.2.1 = (z.known c rq sd res.1.1).keyCheck [] ∧
      (∀ K, SeedOk Hid res.2 (ownRead (rq.plan.roles (lacking K)) rq sd (res.1.1 K sd))) ∧
      ∀ g y, PartPt y → res.2.priv g y = t.priv g y := by
  intro res hres
  refine ⟨lawWith_leaves (seedsZ_sid H E c a sk piece rq sd z s) t res hres,
    lawWith_leaves (seedsZ_eq _ c rq sd z s) t res hres, fun K => ?_,
    apart_keeps_partPt Hid kn (seedsZ_callsD _ c (labelled_calls H E c a sk piece) rq sd z s) t res hres⟩
  exact apart_seeds_ok Hid kn (seedsZ_answers H E c a sk piece rq sd z s []) t (fun e he => by cases he) res hres _
    (List.mem_map.2 ⟨K, List.mem_finRange K, rfl⟩)

theorem run_ask_mac (k : B32) (m : MacIn F M) (s : Protocol.State M × Sid) (t : PSt F M) :
    lawWith (apart Hid kn) ((labelled (F := F) (M := M) H E c a sk piece false).run (ask' (Call.mac k m)) s) t =
      (apart Hid kn (.mac (dec k, s.2) m) t).map fun u => ((u.1, s), u.2) := by
  rfl

/-- A MAC call changes the host's private tables at its own point alone. -/
theorem apart_mac_only (n : Place) (m : MacIn F M) (t : PSt F M) :
    ∀ u ∈ (apart Hid kn (.mac n m) t).support, ∀ g y, u.2.priv g y ≠ t.priv g y → g = (n, grp (macSlot m)) ∧ y = .mac 0 m := by
  intro u hu g y hne
  simp only [apart] at hu
  split_ifs at hu
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    dsimp only at hne
    by_cases hg : g = (n, grp (macSlot m))
    · refine ⟨hg, ?_⟩
      subst hg
      simp only [update_self] at hne
      by_contra hy
      rw [(mem_ro _ hw).1, update_of_ne hy] at hne
      exact hne rfl
    · rw [update_of_ne hg] at hne; exact absurd rfl hne
  · rw [(PMF.mem_support_pure_iff _ _).1 hu] at hne; exact absurd rfl hne
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu; exact absurd rfl hne
  · rw [(PMF.mem_support_pure_iff _ _).1 hu] at hne; exact absurd rfl hne
end SeedsZ
end Nunatak.Engine.Bound
