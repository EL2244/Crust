import Graupel.Moves.Proof.MirrorVaultAsk
import Graupel.Moves.Quantum.Proof.SteadyStores
import Graupel.Moves.Quantum.Statement.Front
/-! # The kept pads and gate values are those of the stores on hidden keys -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (go_bind go_map go_pure)
open Graupel.Reshare.Moves.Steady (Cache Spare cached gather)
variable {E : Evaluator} {L : Line} {kem : Kem} {v v' : Vault L kem} {h : Label L kem.CT} {k : Key} {y : PrfInput} {c : Cache}

/-- The run that made the key has its mark. -/
def Marked (v : Vault L kem) (h : Label L kem.CT) : Prop :=
  ∀ rid, ((∃ s, h = .coin s (some rid)) ∨ ∃ c i j, h = .pair c (some rid) i j) → (v.inner rid).isSome
theorem Clean.marked {l x} (clean : Clean l) (j : Joined (v, l)) (m : .event (.used h k x true) ∈ l) : Marked v h := fun rid e => by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem m
  exact j rid (List.mem_append_right _ (List.mem_cons_of_mem _ (by_contra fun n => clean.2 ⟨_, t, List.suffix_append .., .inr ⟨_, _, _,
    uses_event, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rid, e.imp_right .inl, n⟩))))))⟩⟩)))
theorem secret_later (D : Data L kem) (a : v.Later v') (m : Marked v h) : D.secret v' h k (.base y) = D.secret v h k (.base y) := by
  have same {o : Option Digest} (e : ∀ d, o = some d → (v.inner d).isSome) : v'.Inner o = v.Inner o :=
    propext (forall₂_congr fun d u => by obtain ⟨b, q⟩ := Option.isSome_iff_exists.1 (e d u); rw [q, a.inner d b q])
  unfold Data.secret
  rcases h with _ | ⟨⟨c, i⟩, o⟩ | ⟨c, o, i, j⟩ | _ | _
  any_goals rfl
  · simp only [tabled, means, secret, same fun d e => m d (.inl ⟨_, congrArg (Label.coin (c, i)) e⟩)]
  · simp only [tabled, means, secret, same fun d e => m d (.inr ⟨_, _, _, congrArg (Label.pair c · i j) e⟩)]
theorem spare_tag {x : PrfIn kem.CT} (s : Spare y) (e : tagOf x = tagOf (.base y)) : x = .base y := by
  cases y; exacts [tag_pad e, tag_gate e, s.elim]
/-- Each kept value is the value under a key that is shown. -/
def Cached (D : Data L kem) (v : Vault L kem) (c : Cache) : Prop := ∀ k y, ∀ r ∈ c k y, ∃ h,
  .used h k (.base y) true ∈ v.log ∧ ¬ v.Hidden h ∧ Marked v h ∧ r = D.secret v h k (.base y)
/-- Each pad and gate value under a key that is shown is kept. -/
def Full (v : Vault L kem) (c : Cache) : Prop := ∀ h k y, Spare y → .used h k (.base y) true ∈ v.log → ¬ v.Hidden h → (c k y).isSome
theorem Cached.later {D : Data L kem} (u : Cached D v c) (a : v.Later v') : Cached D v' c := fun k y r e =>
  let ⟨h, m, n, j, q⟩ := u k y r e
  ⟨h, a.log m, a.shown n, fun d w => let ⟨b, z⟩ := Option.isSome_iff_exists.1 (j d w); Option.isSome_of_mem (a.inner d b z),
    q.trans (secret_later D a j).symm⟩
theorem Full.later (u : Full v c) (a : v.Later v') (f : v'.fallen ⊆ v.fallen) : Full v' c := fun h k y s m n =>
  have n' : ¬ v.Hidden h := fun q => n ⟨fun e => q.1 (f e), fun e => q.2 (f e)⟩
  u h k y s ((a.new h k y m).resolve_right n') n'
/-- One round of gather. -/
def keep (v : Vault L kem) (c : Cache) (e : Event L kem.CT) : Lower E L kem Cache := match e with
  | .used h k (.base y) true => if Spare y ∧ ¬ v.Hidden h ∧ c k y = none then
      (fun r => update c k (update (c k) y (some r))) <$> v.peek relayed k (.base y) else pure c
  | _ => pure c
theorem gather_eq (v : Vault L kem) (c : Cache) : gather (E := E) v c = v.log.foldlM (keep v) c := rfl
theorem noDraw_peek (v : Vault L kem) (k x) : NoDraw (v.peek (relayed (E := E)) k x) :=
  Falls.Wide.noDraw_elim (noDraw_call _) fun _ => Aid.noDraw_secret ..
theorem noDraw_cached (v : Vault L kem) (c k x) : NoDraw (v.peek (cached (E := E) c) k x) := Falls.Wide.noDraw_elim (noDraw_call _) fun h => by
  cases x
  case base => exact Falls.Wide.noDraw_ite trivial (Aid.noDraw_secret ..)
  all_goals exact Aid.noDraw_secret v h k _
theorem noDraw_gather (v : Vault L kem) (c) : NoDraw (gather (E := E) v c) := by
  rw [gather_eq]
  induction v.log generalizing c with
  | nil => trivial
  | cons e l ih =>
    refine noDraw_bind ?_ ih
    unfold keep; split
    exacts [Falls.Wide.noDraw_ite (noDraw_map _ (noDraw_peek ..)) trivial, trivial]
/-- While no party has read the PRF, there is nothing to keep. -/
theorem gather_asked (a : ∀ e ∈ v.log, ∃ k x, e = .asked k x) (c) : gather (E := E) v c = pure c := by
  rw [gather_eq]
  generalize v.log = l at a
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨_, _, rfl⟩ := a e List.mem_cons_self; exact ih fun e m => a e (List.mem_cons_of_mem _ m)
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} (T : Tools) (sane : Sane Γ s) (calm : s.Calm)
include T sane calm
/-- The classical step for a call, with no entry in the logs. -/
theorem Rel.peek (r : G.Rel Γ s t) (k x) :
    ∃ b, go G.reply (t.h.vault.peek relayed k x) (t.m, t.b) = (G.D.known s.v k x, t.m, b) ∧ G.Rel Γ s ⟨t.h, t.m, b⟩ := by
  have l := r.level sane
  obtain ⟨γ, e, low⟩ := T.asks _ _ _ G _ _ _ _ _ _ _ _ _ k x (r.apart calm) calm.2 l.events l.same l.tie l.low r.tidy r.calm
  have e' := (go_map ..).symm.trans e
  exact ⟨_, Prod.ext (congrArg (·.1.1) e') (congrArg (·.2) e'), r.reads (b := { t.b with gate := γ }) ⟨l.same, l.events, l.tie.frame (fun _ => id) (List.Subset.refl _)
    (List.Subset.refl _) l.tie.full rfl rfl rfl rfl, low⟩ ⟨γ, rfl⟩ (.refl _) (List.Subset.refl _)⟩
/-- A look gets one value on both sides. -/
theorem Rel.look (r : G.Rel Γ s t) (kept : Cached G.D s.v c) (full : Full s.v c) (k x) :
    ∃ b, go G.reply (t.h.vault.peek (cached c) k x) (t.m, t.b) = (G.D.known s.v k x, t.m, b) ∧ G.Rel Γ s ⟨t.h, t.m, b⟩ := by
  have events e := (sane.events e).2
  have old := r.peek T sane calm k x
  unfold Vault.peek at old ⊢
  rw [r.same.shown calm.2 events] at old ⊢
  cases q : s.v.shown k x with
  | none => rw [q] at old; exact old
  | some h =>
    rw [q] at old
    cases x
    case base y =>
      by_cases w : Spare y
      swap; · simpa only [Option.elim_some, cached, if_neg w] using old
      obtain ⟨⟨x, tag, m⟩, n⟩ := Vault.shown_some q
      obtain rfl := spare_tag w tag
      obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (full h k y w m n)
      obtain ⟨h', m', -, -, rfl⟩ := kept k y a e
      obtain rfl := calm.2.one_claim (events _ m) (events _ m') rfl
      exact ⟨t.b, by simp only [Option.elim_some, cached, if_pos w, e, Data.known, q]; rfl, r⟩
    all_goals exact old
/-- After a corruption, front keeps all values whose key is shown. -/
theorem Rel.gather (j : Joined (s.v, s.l)) (r : G.Rel Γ s t) (kept : Cached G.D s.v c) :
    ∃ c' b, go G.reply (gather t.h.vault c) (t.m, t.b) = (c', t.m, b) ∧ G.Rel Γ s ⟨t.h, t.m, b⟩ ∧ Cached G.D s.v c' ∧ Full s.v c' := by
  have events e := (sane.events e).2
  have hid := r.same.toTwin.hidden
  suffices ∀ l ⊆ t.h.vault.log, ∀ c b, G.Rel Γ s ⟨t.h, t.m, b⟩ → Cached G.D s.v c → ∃ c' b',
      go G.reply (l.foldlM (keep t.h.vault) c) (t.m, b) = (c', t.m, b') ∧ G.Rel Γ s ⟨t.h, t.m, b'⟩ ∧ Cached G.D s.v c' ∧
      ∀ k y, ((c k y).isSome ∨ Spare y ∧ ∃ h, .used h k (.base y) true ∈ l ∧ ¬ s.v.Hidden h) → (c' k y).isSome by
    obtain ⟨c', b, e, r', u, all⟩ := this _ (List.Subset.refl _) c t.b r kept
    refine ⟨c', b, e, r', u, fun h k y w m n => all k y (.inr ⟨w, h, ?_, n⟩)⟩
    obtain ⟨x, tag, m⟩ := r.same.covers _ _ _ m
    exact spare_tag w tag ▸ m
  intro l
  induction l with
  | nil => exact fun _ c b r u => ⟨c, b, rfl, r, u, fun _ _ e => e.resolve_right nofun⟩
  | cons e l ih =>
    intro sub c b r u
    obtain ⟨c₁, b₁, e₁, r₁, u₁, new⟩ : ∃ c₁ b₁, go G.reply (keep t.h.vault c e) (t.m, b) = (c₁, t.m, b₁) ∧ G.Rel Γ s ⟨t.h, t.m, b₁⟩ ∧
        Cached G.D s.v c₁ ∧ ∀ k y, ((c k y).isSome ∨ Spare y ∧ ∃ h, .used h k (.base y) true = e ∧ ¬ s.v.Hidden h) → (c₁ k y).isSome := by
      unfold keep; split
      swap; · rename_i n; exact ⟨c, b, rfl, r, u, fun _ _ a => a.resolve_right fun ⟨_, _, q, _⟩ => n _ _ _ q.symm⟩
      rename_i h k y
      split_ifs with w
      swap
      · refine ⟨c, b, rfl, r, u, fun _ _ a => a.elim id ?_⟩
        rintro ⟨a', _, ⟨⟩, n⟩
        exact Option.isSome_iff_ne_none.2 fun z => w ⟨a', hid ▸ n, z⟩
      obtain ⟨b₁, e₁, r₁⟩ := r.peek T sane calm k (.base y)
      have m := r.same.back _ _ _ (sub List.mem_cons_self)
      refine ⟨_, b₁, (go_map ..).trans (by rw [e₁]), r₁, fun k' y' a q => ?_, fun k' y' a => ?_⟩
      all_goals by_cases z : k' = k ∧ y' = y
      · obtain ⟨rfl, rfl⟩ := z
        rw [update_self, update_self] at q
        refine ⟨h, m, hid ▸ w.2.1, calm.2.marked j (events _ m), (Option.some.inj q).symm.trans ?_⟩
        rw [Data.known, calm.2.shown (fun _ _ _ => events _) (.of m) (hid ▸ w.2.1)]; rfl
      · refine u k' y' a ?_
        by_cases z' : k' = k
        · subst z'; rwa [update_self, update_of_ne fun e => z ⟨rfl, e⟩] at q
        · rwa [update_of_ne z'] at q
      · obtain ⟨rfl, rfl⟩ := z; rw [update_self, update_self]; rfl
      · have a := a.resolve_right (by rintro ⟨_, _, ⟨⟩, _⟩; exact z ⟨rfl, rfl⟩)
        by_cases z' : k' = k
        · subst z'; rwa [update_self, update_of_ne fun e => z ⟨rfl, e⟩]
        · rwa [update_of_ne z']
    obtain ⟨c₂, b₂, e₂, r₂, u₂, all⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m)) c₁ b₁ r₁ u₁
    refine ⟨c₂, b₂, (go_step e₁).trans e₂, r₂, u₂, fun k y a => all k y ?_⟩
    rcases a with a | ⟨w, h, m, n⟩
    · exact .inl (new k y (.inl a))
    · exact (List.mem_cons.1 m).imp (fun q => new k y (.inr ⟨w, h, q, n⟩)) fun m => ⟨w, h, m, n⟩
end World
end Graupel.Reshare.Moves.Mirror
