import MoulinMajority.Proof.CallWireFrame
import MoulinMajority.Proof.CallWirePut
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β ι : Type} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G}

variable (k g) in
def Soft (p : W G α) : Prop := ∀ s σ, Clean (sh σ) → Tr k g p s σ fun _ s' σ' => s' = s ∧ On g σ σ'
theorem soft_bind {p : W G α} {f : α → W G β} (h : Soft k g p) (u : ∀ a, Soft k g (f a)) : Soft k g (p >>= f) := fun s σ c =>
  tr_bind ((h s σ c).mono fun a _ _ ⟨e, o⟩ => by
    subst e; cases a
    exacts [⟨rfl, o⟩, (u _ _ _ o.clean).mono fun _ _ _ v => ⟨v.1, o.trans v.2⟩])
theorem soft_pure {a : α} : Soft k g (pure a) := fun _ _ c => tr_pure ⟨rfl, .refl c⟩
theorem soft_fail : Soft k g (failure : W G α) := fun _ _ c => tr_fail ⟨rfl, .refl c⟩
theorem soft_need {p : Prop} : Soft k g (need' p) := by unfold need'; split_ifs; exacts [soft_pure, soft_fail]
theorem soft_mapM {f : ι → W G α} (L : List ι) (h : ∀ i, Soft k g (f i)) : Soft k g (L.mapM f) := by
  induction L with
  | nil => exact soft_pure
  | cons i L ih => rw [List.mapM_cons]; exact soft_bind (h i) fun _ => soft_bind ih fun _ => soft_pure
theorem tr_soft {p : W G α} {f : α → W G β} {Q} (h : Soft k g p) (c : Clean (sh σ)) (n : ∀ σ', On g σ σ' → Q none s σ')
    (u : ∀ a σ', On g σ σ' → Tr k g (f a) s σ' Q) : Tr k g (p >>= f) s σ Q := tr_bind ((h s σ c).mono fun a _ _ ⟨e, o⟩ => by
  subst e; cases a
  exacts [n _ o, u _ _ o])
theorem share_held {s : State G} {S key K j} (hj : j ∈ S) (h : (s.share (.batch S key K) j).isSome) : ∃ v, (j, key, v) ∈ s.stored :=
  ⟨_, share_mem hj h⟩
theorem start_mem {j t b} {z z' : GameState G} (h : Keep.Moves g (.move (.start j t)) z (.sent b) z') : j ∈ t.parties ∪ t.receivers := by
  refine Core.of_leaves _ (P := fun x : Response G × GameState G => x.1 = .quiet ∨ j ∈ t.parties ∪ t.receivers) ?_ _ h |>.resolve_left nofun
  show Leaves _ (_ <$> StateT.run (if _ then _ else _) z.2)
  split_ifs with c
  exacts [.inr (mem_sdiff.1 c.2.1).1, .inl rfl]
variable (B : Base k g)
include B
theorem soft_sec {x free} : Soft k g (down (.sec x free)) := fun _ _ c => Tr.mono (sure_sec B c) fun _ _ _ ⟨_, _, e, v⟩ => ⟨e, v.1⟩
theorem soft_keyHash (key : KeyInfo) : Soft k g (keyHash key) := soft_bind (fun _ _ c => Tr.mono (sure_down (P := fun _ σ' => On g _ σ')
  fun _ _ h => step_on B c h (congrArg (·.1) (h.does B.ok).1)) fun _ _ _ ⟨_, _, e, v⟩ => ⟨e, v⟩) fun _ => soft_bind (soft_sec B) fun _ => soft_sec B
variable (g) in
def Started (j : Party G) (data : Bytes) (s : Wires G) (y : Option Bytes) (z' : St G) : Prop := z'.1.stored = s.stored ∧
  ((y = none ∧ z'.1.links = s.links) ∨ ∃ l : Link G, encode l.parts = data ∧ z'.1.links.length = s.links.length + 1 ∧
    l = { stat l with keys := l.keys } ∧ l.party = j ∧ putLink l {} ∈ z'.1.links ∧ (Batch l.task → Put g l s.links.length (.sent {}) y z' ∧
      (∀ S key K, l.task = .batch S key K → ∃ v, (j, key, v) ∈ (lt z'.2).stored) ∧ ∃ a ∈ (wd z'.2).runs[l.first]?, ∃ s f,
        l.task.plan.party l.task j = .send s f ∧ a.party = j ∧ a.transcript = ⟨l.task, []⟩ ∧ a.wait = some f ∧ a.log.head? = some (s, ({} : Message G)) ∧ a.own.1.received = 0))
omit B in
theorem soft_message (b : Message G) : Tr k g (l.message b) s σ fun _ s' _ => s' = s := fun _ _ _ m =>
  (path_keep (fun _ => True) (pres_message (hit := fun _ => True) (I := (· = s)) b s rfl) (fun _ _ _ _ _ _ _ => trivial) trivial m).1.1
theorem tr_launch {t j parts v keys} (cl : Clean (sh σ)) :
    Tr k g (launch k t s j parts v keys) s σ fun y s' σ' => Started g j (encode parts) s y (s', σ') := by
  have no {σ'} : Started g j (encode parts) s none (s, σ') := ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  unfold launch
  refine tr_need (fun _ => no) fun _ => tr_then (P := fun c σ₁ => On g σ σ₁ ∧ c = (wd σ).runs.length) (sure_down fun _ _ h =>
    ⟨step_on B cl h (congrArg (·.1) (h.does B.ok).1.1), (h.does B.ok).1.2⟩) ?_
  rintro _ σ₁ ⟨o₁, rfl⟩
  refine tr_then (P := fun y σ₂ => Clean (sh σ₂) ∧ Keep.Moves g (.move (.start j t)) σ.1.1 y σ₂.1.1) (sure_down fun _ _ h =>
    ⟨(B.shut G k g B.ok B.law _ _ _ _ h o₁.clean).1, o₁.z ▸ (h.does B.ok).1.2⟩) ?_
  rintro y σ₂ ⟨c₂, mv⟩
  rcases start_cases mv with ⟨rfl, -⟩ | ⟨rfl, e₂, sh', a, m, f, ra, a1, a2, a3, a4, a5, a6⟩
  · exact tr_fail no
  refine tr_soft (soft_sec B) c₂ (fun _ _ => no) fun _ σ₃ o₃ => tr_soft (soft_mapM _ fun i => soft_bind soft_need fun _ =>
    soft_bind (soft_sec B) fun y => by cases y; exacts [soft_fail, soft_pure]) o₃.clean (fun _ _ => no) fun sent σ₄ o₄ => ?_
  extract_lets jp
  suffices u : ∀ σ₅, On g σ₂ σ₅ → Tr k g (jp ()) s σ₅ _ by
    split_ifs
    exacts [tr_soft (soft_sec B) o₄.clean (fun _ _ => no) fun _ _ o => u _ ((o₃.trans o₄).trans o), u _ (o₃.trans o₄)]
  refine fun σ₅ o₅ => tr_then (sure_sec B o₅.clean) fun nonce σ₆ ⟨o₆, _, hn⟩ => tr_then (sure_mapM (fun s _ c => c < s.names.length)
    (fun _ _ _ _ h u => u.trans_le h.names.length_le) _ o₆.clean fun _ _ σ o => (sure_sec B o.clean).mono fun c σ' v => ⟨v.1, ?_⟩)
    fun seeds σ₇ ⟨o₇, hs⟩ => tr_modify ?_
  · have : (sh (view σ')).names.length = (sh (view σ)).names.length + 1 := by rw [v.2.2.2]; simp
    exact v.2.2.1 ▸ this ▸ Nat.lt_succ_self _
  have o₇ := (o₅.trans o₆).trans o₇
  generalize hl : ({
      party := j, task := t, parts := parts, runBelow := .inl (wd σ).runs.length, first := (wd σ).runs.length, keys := keys,
      nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) } : Link G) = l
  intro y s' σ₈ path
  have e : s' = { s with links := (s.links ++ [l]).set s.links.length (putLink l {}) } := by
    subst hl; exact soft_message _ _ _ _ path
  refine ⟨by rw [e], .inr ⟨l, by rw [← hl], by simp [e], by rw [← hl]; rfl, by rw [← hl], by simp [e], fun b => ?_⟩⟩
  subst hl
  have lt' (c) (m : c ∈ seeds) : c < (sh σ₇).names.length := by
    obtain ⟨i, h1, rfl⟩ := List.getElem_of_mem m
    exact hs.get (hs.length_eq ▸ h1) h1
  obtain ⟨o₈, pt, -⟩ := tr_put B o₇.clean (s := { s with links := s.links ++ [_] })
    ⟨b, ⟨lt', nofun⟩, hn.2, fun _ => hs.length_eq.symm.trans List.length_range, nofun, fun _ => rfl⟩ (by simp) _ _ _ path
  · have z₈ := (o₇.trans o₈).z
    refine ⟨pt, fun S key K e => ?_, a, ?_, m, f, a1, a2, a3, a4, a5, a6⟩
    · subst e
      have hj : j ∈ S := by simpa [Task.parties, Task.receivers] using start_mem mv
      rw [show lt σ₈ = lt σ from (congrArg (·.2) z₈).trans e₂]; exact share_held hj sh'
    · rw [show wd σ₈ = wd σ₂ from congrArg (·.1) z₈, show (wd σ₂).runs = _ from ra]; exact List.getElem?_concat_length
omit B in
theorem starts_of (shut : ShutStep) (vault : Vaulted) : Starts := fun G k g ok law j data z y z' h m => by
  have B : Base k g := ⟨shut, vault, ok, law⟩
  have no {σ'} : Started g j data z.1 none (z.1, σ') := ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  exact opening_rule k z.1 (fun q => ∀ σ, Clean (sh σ) → Tr k g q z.1 σ fun y s' σ' => Started g j data z.1 y (s', σ'))
    (fun q => Tr k g q z.1 z.2 fun y s' σ' => Started g j data z.1 y (s', σ')) (fun _ u => tr_get (u _ h.2.2)) (fun _ _ => tr_fail no)
    (fun _ _ u σ c => tr_need (fun _ => no) fun _ => u σ c)
    (fun key _ u σ c => tr_soft (soft_keyHash B key) c (fun _ _ => no) fun y σ' o => u y σ' o.clean)
    (fun parts _ _ _ e σ c => Byte.decode_sound _ _ e ▸ tr_launch B c) y z'.1 z'.2 m
end MoulinMajority.ByteBlame.Road
