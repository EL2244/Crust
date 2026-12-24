import Sylvanite.Spec.Math.Passwords.RaidLin
import Sylvanite.Proof.Math.Passwords.RaidDrift
import Sylvanite.Proof.Math.Passwords.LinHarden
import Sylvanite.Spec.Passwords.HardenRaid
/-! The raid uses each session once. -/
namespace Sylvanite.Pw.Raid
open Final Harden
variable [Channel]
variable {K S St SK K' St' SK' : Type} {F : Maps K St SK K' St' SK'} (shape : Bytes → Option Shape) (rates : Rate × Rate)

def Site.held (s : Site K St SK) : List St := s.jobs.flatMap fun j => j.elim [] (·.p.held)
abbrev Site.by (F : Maps K St SK K' St' SK') (s : Site K St SK) := s.map F.k F.st F.sk

theorem Site.refs_map (f : K → K') (g : St → St') (h : SK → SK') (s : Site K St SK) :
    (s.map f g h).secrets.map Prod.fst = s.secrets.map Prod.fst := by simp [Site.map, Function.comp_def]
theorem Site.job_map (s : Site K St SK) (j : ℕ) : (s.by F).jobs[j]?.join = s.jobs[j]?.join.map (Job.map F.st) := by
  simp only [Site.map, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
theorem Site.close_map (s : Site K St SK) (j : ℕ) : (s.by F).close j = (s.close j).by F := by
  simp [Site.map, Site.close, List.map_set]

theorem nat_send (s : Site K St SK) (t m n) : Nat' F (Prod.map id (Site.by F)) (s.send shape rates t m n)
    ((s.by F).send shape rates t m n) := by
  unfold Site.send
  have e : ((n.live.filterMap ((s.by F).secrets[·]?)).map fun k => (k.1, k)) =
      ((n.live.filterMap (s.secrets[·]?)).map fun k => (k.1, k)).map (Prod.map id F.keyed.sk) := by
    simp only [Site.map, filterMap_get, List.map_map]; rfl
  simp only [e]
  refine (Nat'.logged (Nat'.run_id (nat_serve (F := F.keyed) ..)) _).bind fun o => .pure' ?_
  rcases o with ⟨_ | _, _⟩ <;> rfl
theorem tr_send {β} (s : Site K (S × ℕ) SK) (t m n) {pre post} {f : _ → Hon K (S × ℕ) SK β}
    (h : ∀ o : _ × Site K (S × ℕ) SK, o.2.jobs = s.jobs → Tr pre (f o) post) :
    Tr pre (s.send shape rates t m n >>= f) post := by
  unfold Site.send
  rw [bind_assoc]
  refine .calm_bind (Tr.logged (Tr.calm_run (tr_serve ..)) _) fun o => h _ ?_
  rcases o with ⟨_ | _, _⟩ <;> rfl

theorem nat_begin (s : Site K St SK) (c) {first first'} (h : ∀ w, NatP F (m3 F.st) (first w) (first' (w.map F.k))) :
    Nat' F (Prod.map id (Site.by F)) (s.begin c first) ((s.by F).begin c first') :=
  (Nat'.run ((nat_web c _).bind h)).bind fun o => by
    rcases o with _ | ⟨m, p, k⟩ <;> exact .pure' (by simp [Site.map, Job.map, Waiting.map])
theorem tr_begin (s : Site K (S × ℕ) SK) (c) {first} (h : ∀ w, TrP [] (first w) fun o => o.2.1.held) :
    Tr s.held (s.begin c first) fun o => o.2.held :=
  .bind s.held (Tr.run (TrP.calm_bind (tr_web c _) h)) (.refl _) fun o => by
    rcases o with _ | ⟨m, p, k⟩
    · exact .pure' (by simp [Site.held, orNil, List.Subperm.refl])
    · exact .pure' (by simpa [Site.held, orNil] using List.perm_append_comm.subperm)

theorem nat_finish (s : Site K St SK) (j : Job St) (r x) :
    Nat' F (Prod.map id (Site.by F)) (s.finish j r x) ((s.by F).finish (j.map F.st) r x) := by
  obtain ⟨t, m, p, _ | _ | _⟩ := j
  · exact (Nat'.run_id (nat_enrolled ..)).map fun _ => rfl
  all_goals exact (Nat'.run_id (nat_verified ..)).map fun _ => rfl
theorem tr_finish {s s' : Site K (S × ℕ) SK} {i j} (e : s.jobs[i]?.join = some j) (e' : s'.jobs = s.jobs) (r x) :
    Tr s.held ((s'.close i).finish j r x) fun o => o.2.held := by
  have := (flatMap_set (fun j : Option (Job (S × ℕ)) => j.elim [] (·.p.held)) s.jobs
    (Option.join_eq_some_iff.1 e) none).subperm
  rw [← e'] at this
  replace this : (j.p.held ++ (s'.close i).held).Subperm s.held := by simpa [Site.held, Site.close, e'] using this
  obtain ⟨t, m, p, _ | _ | _⟩ := j
  · exact .map _ (Tr.run (tr_enrolled ..)) this fun o => by cases o <;> exact .refl _
  all_goals exact .map _ (Tr.run (tr_verified ..)) this fun o => by cases o <;> exact .refl _

theorem nat_kind {β} {c c'} {f : β → Kind} (h : NatP F (m3 F.st) c c') :
    NatP F (m3 F.st) (Prod.map id (Prod.map id f) <$> c) (Prod.map id (Prod.map id f) <$> c') := h.map fun _ => rfl
theorem tr_kind {β} {c : Party K (S × ℕ) SK (Bytes × Waiting (S × ℕ) × β)} {f : β → Kind}
    (h : TrP [] c fun o => o.2.1.held) : TrP [] (Prod.map id (Prod.map id f) <$> c) fun o => o.2.1.held :=
  h.map fun _ => .refl _

def Op.plain : Op → Prop | .key | .load .. => False | _ => True

theorem nat_step (b) (q : Op) (hq : q.plain) (s : Site K St SK) :
    Nat' F (Prod.map id (Site.by F)) (Site.step shape rates b q s) (Site.step shape rates b q (s.by F)) := by
  cases q
  case key | load => exact hq.elim
  case corrupt i =>
    change Nat' _ _ _ ((s.secrets.map _)[i]?.elim _ _)
    rw [List.getElem?_map]
    exact .elim _ (.pure' rfl) fun _ => (Nat'.corrupt _).map fun _ => rfl
  case draw => exact .ite (fun _ => .pure' rfl) fun _ => Nat'.map (Nat'.coin _) fun _ => rfl
  case send => exact nat_send ..
  case enrol => exact nat_begin s _ fun _ => .bind_id (.check ..) fun _ => .bind_id (.need_id ..) fun _ => nat_kind (nat_enrol ..)
  case verify => exact nat_begin s _ fun _ => .bind_id (.need_id ..) fun _ => nat_kind (nat_verify ..)
  case rekey => exact nat_begin s _ fun _ => .bind_id (.need_id ..) fun _ => nat_kind (nat_rekey ..)
  case again =>
    exact .elim_id _ (.pure' rfl) fun _ => nat_begin _ _ fun _ => .bind_id (.need_id ..) fun _ => nat_kind (nat_verify ..)
  case deliver j n =>
    simp only [Site.step, Site.job_map]
    refine .elim _ (.pure' rfl) fun job => (nat_send shape rates s _ _ _).bind fun o => ?_
    rcases o with ⟨_ | _, s'⟩
    · exact .pure' rfl
    · simp only [Prod.map_apply, id, Site.close_map]
      exact (nat_finish ..).map fun _ => rfl
  case reply j r =>
    simp only [Site.step, Site.job_map, Site.close_map, Site.bends, Site.holds, Site.refs_map]
    exact .elim _ (.pure' rfl) fun job => .ite (fun _ => (nat_finish ..).map fun _ => rfl) fun _ => .pure' rfl
  case steal i =>
    refine .pure' ?_
    change s.made[i]?.elim _ _ = _
    cases s.made[i]? <;> rfl

theorem tr_step (b) (q : Op) (hq : q.plain) (s : Site K (S × ℕ) SK) :
    Tr s.held (Site.step shape rates b q s) fun o => o.2.held := by
  cases q
  case key | load => exact hq.elim
  case corrupt => refine Tr.elim _ (.pure' ?_) fun _ => .calm_map (.corrupt _) fun _ => ?_ <;> exact .refl _
  case draw => refine Tr.ite (fun _ => .pure' ?_) fun _ => .calm_map (.coin _) fun _ => ?_ <;> exact .refl _
  case send t m n =>
    have := tr_send shape rates s t m n (f := pure) (pre := s.held) (post := fun o => o.2.held) fun o e =>
      .pure' (by simp [Site.held, e, List.Subperm.refl])
    rwa [bind_pure] at this
  case enrol => exact tr_begin s _ fun _ => .calm_bind (.check ..) fun _ => .calm_bind (.need ..) fun _ => tr_kind (tr_enrol ..)
  case verify => exact tr_begin s _ fun _ => .calm_bind (.need ..) fun _ => tr_kind (tr_verify ..)
  case rekey => exact tr_begin s _ fun _ => .calm_bind (.need ..) fun _ => tr_kind (tr_rekey ..)
  case again =>
    exact Tr.elim _ (.pure' (.refl _)) fun _ => tr_begin s _ fun _ =>
      .calm_bind (.need ..) fun _ => tr_kind (tr_verify ..)
  case deliver j n =>
    simp only [Site.step]
    rcases e : s.jobs[j]?.join with _ | job
    · exact .pure' (.refl _)
    refine tr_send shape rates s _ _ _ fun o e' => ?_
    rcases o with ⟨_ | _, s'⟩
    · exact .pure' (by simp [Site.held, show s'.jobs = s.jobs from e', List.Subperm.refl])
    · exact .map [] (tr_finish e e' ..) (by simp [List.Subperm.refl]) fun _ => by simp [List.Subperm.refl]
  case reply j r =>
    simp only [Site.step]
    rcases e : s.jobs[j]?.join with _ | job
    · exact .pure' (.refl _)
    exact .ite (fun _ => .map [] (tr_finish e rfl ..) (by simp [List.Subperm.refl]) fun _ => by
      simp [Site.held, List.Subperm.refl]) fun _ => .pure' (.refl _)
  case steal i =>
    simp only [Site.step]
    cases s.made[i]? <;> exact .pure' (.refl _)

def shaped {α} (b : Bool) (win : ∀ {K St SK}, α → Site K St SK → Prop) : Shaped (raid shape rates b win) :=
  ⟨fun F s => s.by F, Site.held⟩

theorem step_lin {α} (b : Bool) (win : ∀ {K St SK}, α → Site K St SK → Prop) {K S SK} (q) (s : Site K S SK) (s' T)
    (h : (shaped shape rates b win).Rel s s' T) :
    Lin (fun o o' T' => o.1 = o'.1 ∧ (shaped shape rates b win).Rel o.2 o'.2 T') T
      (Site.step shape rates b q s) (Site.step shape rates b q s') := by
  let Z : Shaped (raid shape rates b win) := ⟨fun F s => s.by F, Site.held⟩
  change Z.Rel s s' T at h
  change Lin (fun o o' T' => o.1 = o'.1 ∧ Z.Rel o.2 o'.2 T') T ((raid shape rates b win).step q s)
    ((raid shape rates b win).step q s')
  by_cases hq : q.plain
  · exact Z.step _ (fun F s => nat_step shape rates b q hq s) (fun s => tr_step shape rates b q hq s) h
  obtain ⟨s₀, rfl, rfl, o⟩ := h
  have up : ∀ (l : List (Option K)) (l' : List (Option SK)) (a : List (Key _)) (a' : List (Key _)), Z.Rel
      { Z.map (toReal _ _) s₀ with
        secrets := (Z.map (toReal _ _) s₀).secrets ++ a.map (Prod.map id (toReal (T.ks ++ l) (T.sks ++ l')).sk)
        keys := (Z.map (toReal _ _) s₀).keys ++ a'.map (Prod.map id (toReal (T.ks ++ l) (T.sks ++ l')).k) }
      { Z.map (toNum _ _) s₀ with
        secrets := (Z.map (toNum _ _) s₀).secrets ++ a.map (Prod.map id (toNum (T.ks ++ l) (T.sks ++ l')).sk)
        keys := (Z.map (toNum _ _) s₀).keys ++ a'.map (Prod.map id (toNum (T.ks ++ l) (T.sks ++ l')).k) }
      ⟨T.sks ++ l', T.ks ++ l, T.sts⟩ := fun l l' a a' =>
    ⟨{ s₀ with secrets := s₀.secrets.map (Prod.map id (In.up l')) ++ a
               keys := s₀.keys.map (Prod.map id (In.up l)) ++ a' },
      by simp only [Z, Site.map, List.map_map, List.map_append]; rfl,
      by simp only [Z, Site.map, List.map_map, List.map_append]; rfl, o⟩
  cases q
  case key =>
    refine .gen fun r => ?_
    rcases r with _ | ⟨sk, pk, kref⟩
    · exact .pure ⟨rfl, by simpa [Tab.addSK] using up [] [none] [] []⟩
    refine .validate _ _ fun r => .pure ⟨rfl, ?_⟩
    rcases r with _ | k
    · exact up [none] [some sk] [(kref, In.new _ sk)] []
    · exact up [some k] [some sk] [(kref, In.new _ sk)] [(kref, In.new _ k)]
  case load pk kref =>
    refine .validate _ _ fun r => .pure ⟨by cases r <;> rfl, ?_⟩
    rcases r with _ | k
    · simpa [Tab.addK] using up [none] [] [] []
    · have := up [some k] [] [] [(kref, In.new _ k)]
      simp only [List.map_nil, List.append_nil] at this
      exact this
  all_goals exact (hq trivial).elim

theorem raid_linear {α} (b : Bool) (win : ∀ {K St SK}, α → Site K St SK → Prop)
    (hw : ∀ {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') a s, win a (s.map f g h) ↔ win a s) :
    (raid shape rates b win).Linear :=
  (shaped shape rates b win).linear (.pure ⟨{}, rfl, rfl, by simp [shaped, Own, Site.held]⟩)
    (step_lin shape rates b win) (fun _ _ _ => rfl) (fun _ _ => rfl)
    fun F a s => by classical exact decide_eq_decide.2 (hw ..)

theorem Site.fair_map (f : K → K') (g : St → St') (h : SK → SK') (s : Site K St SK) (off a a' p) :
    (s.map f g h).Fair off a a' p ↔ s.Fair off a a' p := by
  simp only [Site.Fair, Site.guesses, Site.refs_map]; rfl

theorem guessing_linear (off g p) : (guessing shape rates off g p).Linear :=
  raid_linear shape rates _ _ fun _ _ _ _ _ => and_congr .rfl (Site.fair_map ..)
theorem sealed_linear (off g p b) : (sealed shape rates off g p b).Linear :=
  raid_linear shape rates _ _ fun _ _ _ _ _ => and_congr .rfl (Site.fair_map ..)
theorem forging_linear (off g p) : (forging shape rates off g p).Linear :=
  raid_linear shape rates _ _ fun _ _ _ _ _ => and_congr .rfl (Site.fair_map ..)
theorem failing_linear : (failing shape rates).Linear := failing_eq shape rates ▸ raid_linear shape rates _ _ fun _ _ _ _ _ => .rfl

end Sylvanite.Pw.Raid
