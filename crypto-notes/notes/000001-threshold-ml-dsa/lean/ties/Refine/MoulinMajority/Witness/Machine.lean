import MoulinMajority.Proof.CallFormParts
import MoulinMajority.Witness.OnBytes.RunScriptTight
import MoulinMajority.Witness.OnBytes.RunWalkAll
import MoulinMajority.Witness.SigningOnBytes.Lap
import MoulinMajority.Witness.SigningOnBytes.MachTop
open MoulinMajority MoulinMajority.Approvals
/-! # The moves of key generation and of a batch, with the bytes of their messages -/
noncomputable section
namespace Refine.Moulin.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.Sign MoulinMajority.ByteMove.Run.Walk MoulinMajority.ByteMove.Run.OnBytes
open MoulinMajority.ByteBlame.Road (reply_eq testing viewing auditing stepping primed after' isList)
open MoulinMajority.Linking (passAt)
open MoulinMajority.Linking.Keep (openRest short_parts mem_getD)

section
variable (t : MoulinMajority.Task Tri) (n : ℕ) (ν : Bytes) (ct : Sit → Bytes) (b : Message Tri) (j : Sit)
/-- Party j's pieces x in the field f of round n + 1, with its nonce ν, its ciphertexts ct, the body b and tags 0. -/
def Piece (f : MoulinMajority.Field Tri) (x : List Bytes) : Prop := if j ∉ f.senders t then x = [] else match f with
  | .nonces => x = [ν] | .ciphertexts .. => x = (f.targets t j).map ct | .deal d => x = (f.targets t j).map fun i => MoulinMajority.pack (dealForm t d) (b.deal d i)
  | .sum _ φ => x = [MoulinMajority.pack φ b.sum] | .toCoordinator _ φ => x = [MoulinMajority.pack φ b.toCoordinator]
  | .octets _ => x.length = (if n = 0 then t.candidates else if n = 1 then (t.partners j).length else t.audits) ∧ ∀ z ∈ x, z.length = if n ≤ 1 then 192 else 64
  | .batched _ φ => x = MoulinMajority.pack [φ] b.toCoordinator :: (f.targets t j).map fun _ => zeros 32
  | .packed _ => True
  | _ => x = MoulinMajority.pack (f.entry t j) (b.entry j) :: (f.targets t j).map fun _ => zeros 32
def Wrote (p : ByteBlame.Parts Tri) : Prop := p.map (·.1) = at' t n ∧ ∀ y ∈ p, Piece t n ν ct b j y.1 y.2
/-- The bytes y are party j's message in round n + 1. -/
def Said (y : Bytes) : Prop := ∃ p, Wrote t n ν ct b j p ∧ y = ByteBlame.Road.flat p
variable {t n ν ct b j}
theorem Said.late {y ν' ct'} (k : Script.Kind t) (u : Said t (n + 1) ν ct b j y) : Said t (n + 1) ν' ct' b j y := by
  obtain ⟨p, ⟨a, c⟩, e⟩ := u
  refine ⟨p, ⟨a, fun x m => ?_⟩, e⟩
  have v := (shape k).late n x.1 (a ▸ List.mem_map_of_mem m)
  have := c x m
  revert this v; rcases x with ⟨f, x⟩
  cases f <;> first | exact fun _ => id | exact fun v => (v.1 rfl).elim | exact fun v => (v.2 _ _ rfl).elim
theorem rounds (k : Script.Kind t) (j : Sit) : j ∈ t.rounders := List.mem_toFinset.2 (by
  have := k.dealers j
  rcases k with rfl | ⟨_, _, rfl⟩ <;> exact this)
theorem octets_at (k : Script.Kind t) {R} (m : MoulinMajority.Field.octets R ∈ at' t n) : n = 0 ∨ n = 1 ∨ n = 3 := by
  by_contra c
  obtain rfl | ⟨n, rfl⟩ : n = 2 ∨ ∃ e, n = e + 4 := by rcases n with _ | _ | _ | _ | n <;> simp at c ⊢
  · rcases k with rfl | ⟨_, _, rfl⟩ <;> simp [at', Task.rounds] at m
  · rw [show at' t (n + 4) = (t.rounds.drop 4).getD n [] by simp [at', Nat.add_comm]] at m
    revert m
    refine mem_getD (P := fun F => MoulinMajority.Field.octets R ∈ F → False) ?_ (by simp)
    rcases k with rfl | ⟨_, _, rfl⟩ <;> simp [Task.rounds, checkRounds]
end
/-- The link names a seed for each candidate. -/
def Seeds (N : ℕ → Prop) (l : Link Tri) : Prop := l.seeds.length = l.task.candidates ∧ ∀ x ∈ l.seeds, N x
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h} {w : Wires Tri} {s : σ} {α β ι : Type}
variable (L) in
/-- The lengths of what the machine answers on commitments and on the audit. -/
structure Long : Prop where
  commit : ∀ k key y u s, ∃ x, L.act (.sec (.commitHash k key y) u) s x s ∧ x.length = 192
  audit : ∀ l b s, L.act (.audit l b) s ((l.audited.sort (· ≤ ·)).map fun c => L.name s (l.seeds.getD c 0)).flatten s
  sized : ∀ s i, L.named s i → (L.name s i).length = 64
open MoulinMajority.ByteMove.Run.Sign.Mach MoulinMajority.ByteMove.Wit in
theorem machine_long (g : Oracles) (T₁ T₂ : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (h : Bytes → Dig) (hP₁ : Plain T₁) (hP₂ : Plain T₂)
    (hw : ∀ j, wd j ∈ (fixed g drawWideMask).support) (hne : (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0) :
    ∃ tab L, Mach2 g T₁ T₂ rid₁ rid₂ wd tab h L ∧ Long L := by
  obtain ⟨v, hv⟩ := serve_wide g T₁ T₂ ((List.ofFn rid₂).headD 0) wd hw
  have hrun : ∀ ys, ((streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v).prf (label "run") (encode ys)).read 0 64 = mark ys :=
    prf2_run T₁ T₂ ((List.ofFn rid₂).headD 0)
  refine ⟨machTab (streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v) g h, machLow2 _ g _ hrun,
    ⟨mach_fair _ g _, rfl, fun _ => rfl, fun q m r m' a => a.1, fun m => rfl, ?_,
    fun l r p m e y z he ht h2 hrid hmk hd => step_make hrun hP₁ hne hv l r p m e y z he ht h2 hrid hmk hd,
    fun l r p m e y z he hpk hrid hmk hd => step_packed hrun hP₂ l r p m e y z he hpk hrid hmk hd,
    fun l r p m e y z he hd => ⟨(((), z), m.2), ⟨machs_next _ g (machv_oraTab _ g _) l e he r p m.1.2 m.2 y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩⟩, fun k key y u s => ⟨_, ⟨hand_brief kit _ s.1 s.2 k key y u, Pre.refl s⟩, by simp [Stream.read]⟩,
    fun l b m => ⟨handler_of_vwalk kit _ (.audit l b) m.1.2 m.2 _ _ _ (machs_vwalk_map _ List.flatten (machs_shows' _ m.1.2 m.2 (fun c => l.seeds.getD c 0) _)), Pre.refl m⟩,
    fun _ _ a => a⟩
  obtain ⟨pk, m, hmem, hk, hcore, -, hring⟩ := machs_first (machTab (streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v) g h)
  refine ⟨pk, m, hmem, hk, hcore, ?_⟩
  show 6 ≤ kit.m - m.2.2.2.length
  rw [hring]
  simp [Run.kit]
section
variable (L) in
/-- Calm, from a state that names the seeds of l. -/
def Seeded (l : Link Tri) (p : W Tri β) (U : β → Prop) : Prop := ∀ w s, Seeds (L.named s) l →
  ∃ b s', Approvals.Path L.act (p w) s (some b, w) s' ∧ L.core s' = L.core s ∧ L.Keeps 0 s s' ∧ U b
variable {l : Link Tri}
theorem Seeded.of {p : W Tri β} {U : β → Prop} (u : Walk.Calm L.toLow 0 p fun b _ => U b) : Seeded L l p U := fun w s _ => u w s (Nat.zero_le _)
theorem Seeded.bind {p : W Tri α} {V} {f : α → W Tri β} {U} (u : Seeded L l p V) (v : ∀ a, V a → Seeded L l (f a) U) : Seeded L l (p >>= f) U := fun w s r => by
  obtain ⟨a, s₁, e, c, k, x⟩ := u w s r
  obtain ⟨b, s₂, e', c', k', x'⟩ := v a x w s₁ ⟨r.1, fun z m => k.2 _ (r.2 z m)⟩
  refine ⟨b, s₂, ?_, c'.trans c, k.trans k', x'⟩
  rw [Byte.wc_bind_eq]
  exact path_bind.2 ⟨(some a, w), s₁, e, e'⟩
theorem Seeded.ret {b : β} {U : β → Prop} (u : U b) : Seeded L l (pure b) U := .of (calm_pure fun _ => u)
theorem Seeded.mapM {f : ι → W Tri α} {V : ι → α → Prop} : ∀ I : List ι, (∀ i ∈ I, Seeded L l (f i) (V i)) → Seeded L l (I.mapM f) (List.Forall₂ V I)
  | [], _ => .ret .nil
  | i :: I, u => by
    rw [List.mapM_cons]
    exact (u i List.mem_cons_self).bind fun a v => (Seeded.mapM I fun j m => u j (List.mem_cons_of_mem _ m)).bind fun _ v' => .ret (.cons v v')
theorem zero_tags' {I : List Sit} {y : List Bytes} (v : List.Forall₂ (fun _ y => y = zeros 32) I y) : y = I.map fun _ => zeros 32 := by
  induction v <;> simp_all
theorem seeded_message (Lg : Long L) (k : Script.Kind l.task) (z : l.attempts = 0) (b : Message Tri) (au : l.n = 3 → l.audited = range l.task.attempts) :
    Seeded L l (l.message b) (Said l.task l.n l.nonce (fun i => (l.sent i).1) b l.party) := by
  have e : l.fields = at' l.task l.n := by simp [Link.fields, z, at']
  have tags {x : Bytes} {f : MoulinMajority.Field Tri} (g : Sit → List Bytes) : Seeded L l ((x ++ ·.flatten) <$> (f.targets l.task l.party).mapM fun j => down (.sec (.tag (l.keys j) (g j))))
      fun y => y = (x :: (f.targets l.task l.party).map fun _ => zeros 32).flatten :=
    (Seeded.mapM (V := fun _ y => y = zeros 32) _ fun _ _ => .of (calm_sec (.tag ..) rfl)).bind fun y v => .ret (by rw [zero_tags' v]; rfl)
  have commit (k key y) : Seeded L l (down (.sec (.commitHash k key y))) fun x : Bytes => x.length = 192 := fun w s _ =>
    let ⟨x, a, c⟩ := Lg.commit k key y rfl s; ⟨x, s, ⟨x, s, a, rfl, rfl⟩, rfl, keeps_refl, c⟩
  have many {κ : Type} (I : List κ) (g : κ → ℕ × Bool × List Bytes) : Seeded L l (List.flatten <$> I.mapM fun i => down (.sec (.commitHash (g i).1 (g i).2.1 (g i).2.2)))
      fun y => ∃ x : List Bytes, (x.length = I.length ∧ ∀ z ∈ x, z.length = 192) ∧ y = x.flatten :=
    (Seeded.mapM (V := fun _ (y : Bytes) => y.length = 192) _ fun i _ => commit (g i).1 (g i).2.1 (g i).2.2).bind fun y v => .ret ⟨y, ⟨v.length_eq.symm, fun z m => by
        obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m
        exact v.get (v.length_eq ▸ u) u⟩, rfl⟩
  unfold Link.message
  refine Seeded.bind (Seeded.mapM (V := fun f y => ∃ x, Piece l.task l.n l.nonce (fun i => (l.sent i).1) b l.party f x ∧ y = x.flatten) _ fun f m => ?_) fun ys v => .ret ?_
  · have u := of_decide_eq_true (List.mem_filter.1 m).2
    replace m := e ▸ (List.mem_filter.1 m).1
    simp only [Piece, if_neg (not_not.2 u)]
    cases f
    case echo | batched => exact fun w s r => let ⟨y, s', a, c, d, e⟩ := tags _ w s r; ⟨y, s', a, c, d, _, rfl, e⟩
    case octets R =>
      intro w s r
      have fin {p : W Tri Bytes} {U : Bytes → Prop} (v : Seeded L l p U) : ∃ b s', Approvals.Path L.act ((p >>= fun x => pure x) w) s (some b, w) s' ∧
          L.core s' = L.core s ∧ L.Keeps 0 s s' ∧ U b := (v.bind fun _ => .ret) w s r
      rcases octets_at k m with e | e | e <;> simp only [Link.entry, e]
      · obtain ⟨y, s', a, c, d, x, v, e'⟩ := fin (many l.seeds.zipIdx fun z => (z.1, false, [l.nonce, le 2 (l.task.number l.party), le 2 z.2]))
        exact ⟨y, s', a, c, d, x, ⟨by simpa [r.1] using v.1, by simpa using v.2⟩, e'⟩
      · obtain ⟨y, s', a, c, d, x, v, e'⟩ := fin (many (l.task.partners l.party) fun j => (l.runs j, true, l.sid :: (l.ends j).map (le 2 ∘ l.task.number)))
        exact ⟨y, s', a, c, d, x, ⟨by simpa using v.1, by simpa using v.2⟩, e'⟩
      · refine ⟨_, s, ⟨_, s, Lg.audit l b s, rfl, rfl⟩, rfl, keeps_refl, _, ⟨by simp [au e, audits_plain k.k], fun z m => ?_⟩, rfl⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 m
        have lt : c < l.seeds.length := by
          rw [Finset.mem_sort, au e, mem_range] at hc; rw [r.1, cands_plain k.k]; omega
        rw [List.getD_eq_getElem _ _ lt]
        exact Lg.sized _ _ (r.2 _ (List.getElem_mem lt))
    case packed => exact .ret ⟨[_], trivial, (List.append_nil _).symm⟩
    case word | image | clear => cases u
    case ciphertexts | deal => exact .ret ⟨_, rfl, List.flatMap_def ..⟩
    all_goals exact .ret ⟨_, rfl, (List.append_nil _).symm⟩
  unfold Said Wrote
  rw [← e]
  generalize l.fields = F at v
  induction F generalizing ys with
  | nil => cases v; exact ⟨[], ⟨rfl, nofun⟩, rfl⟩
  | cons f F ih =>
    by_cases c : l.party ∈ f.senders l.task
    · rw [List.filter_cons_of_pos (by exact decide_eq_true c)] at v
      obtain _ | ⟨⟨x, a, rfl⟩, v⟩ := v
      obtain ⟨p, ⟨a₁, a₂⟩, a₃⟩ := ih _ v
      exact ⟨(f, x) :: p, ⟨congrArg (f :: ·) a₁, List.forall_mem_cons.2 ⟨a, a₂⟩⟩, (congrArg (x.flatten ++ ·) a₃).trans List.flatten_append.symm⟩
    · rw [List.filter_cons_of_neg (by simpa using c)] at v
      obtain ⟨p, ⟨a₁, a₂⟩, a₃⟩ := ih _ v
      exact ⟨(f, []) :: p, ⟨congrArg (f :: ·) a₁, List.forall_mem_cons.2 ⟨(if_pos c).mpr rfl, a₂⟩⟩, a₃⟩
theorem Said.reads {b y} (z : l.attempts = 0) (u : Said l.task l.n l.nonce (fun i => (l.sent i).1) b l.party y) : Reads l b y := by
  have e : l.fields = at' l.task l.n := by simp [Link.fields, z, at']
  obtain ⟨p, ⟨a, c⟩, rfl⟩ := u
  refine ⟨fun nm S T φ m e' u => ?_, fun S φ e' u => ?_⟩ <;> obtain ⟨x, rfl⟩ := ByteBlame.Road.one_part (a.trans (e.symm.trans e')) <;>
    have v := (if_neg (not_not.2 u)).mp (c _ (List.mem_singleton_self _)) <;> dsimp only at v <;> subst v
  · simp [ByteBlame.Road.flat, MoulinMajority.Field.targets, zeros]; omega
  · simp [ByteBlame.Road.flat]
end
theorem can_put_said (Lg : Long L) {P : Bytes → Wires Tri → σ → Prop} (l : Link Tri) (c : ℕ) (x : Response Tri) (k : Script.Kind l.task) (z : l.attempts = 0)
    (sd : Seeds (L.named s) l) (au : l.n = 3 → l.audited = range l.task.attempts)
    (go : ∀ y b op s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → (∀ b', x = .sent b' → b = b' ∧ op = !Sign.Last l ∧ Reads l b y ∧
      Said l.task l.n l.nonce (fun i => (l.sent i).1) b l.party y) → (x = .quiet → y = []) →
      P y { w with links := w.links.set c { l with last := b, isOpen := op } } s₁) : Can L.toLow (l.put c x) w s P := by
  cases x with
  | sent b =>
    refine can_modify ?_
    obtain ⟨y, s₁, p, a, k', v⟩ := seeded_message Lg k z b au _ s sd
    refine ⟨y, _, s₁, p, go y b _ s₁ a k' (fun _ e => ?_) nofun⟩
    cases e; refine ⟨rfl, congrArg (!·) (congrArg l.fields.any (funext fun f => ?_)), v.reads z, v⟩; cases f <;> rfl
  | _ => exact can_modify (can_pure (go _ l.last false s rfl keeps_refl (fun _ e => by cases e) fun e => by cases e <;> rfl))
variable (L w s) in
def Opened (j : Sit) (parts : List Bytes) (t : MoulinMajority.Task Tri) (b : Message Tri) (z : GameState Tri) (y : Bytes) (w' : Wires Tri) (s' : σ) : Prop :=
  ∃ l, let c := (L.core s).1.runs.length
    w' = { w with links := w.links ++ [l] } ∧ L.core s' = z ∧ L.Keeps (if t.attempts = 0 then 2 else 0) s s' ∧
    l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.runBelow = .inl c ∧ l.first = c ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.last = b ∧ l.isOpen ∧
    l.nonce.length = 64 ∧ (t.attempts = 0 → ∀ i ≠ j, (l.sent i).1.length = 1568) ∧
    Seeds (L.named s') l ∧ Said t 0 l.nonce (fun i => (l.sent i).1) b j y
theorem rest_said (Lg : Long L) {j parts t keys b z} (k : Script.Kind t) (ky : Keys w.pk) (r : w.committees = [(0, rosterOf w.pk, hashOf h "cohort" [rosterOf w.pk])])
    (tg : ((at' t 0).filter (j ∈ ·.senders t)).flatMap (·.targets t j) = if t.attempts = 0 then t.partyList.erase j else [])
    (room : t.attempts = 0 → 2 ≤ L.room s) (d : Does o (.start j t) (L.core s) (.sent b) z) :
    Can L.toLow (openRest kit w j parts t keys) w s (Opened L w s j parts t b z) := by
  have S := shape k
  unfold openRest
  obtain ⟨s₁, a₁, c₁, r₁, n₁⟩ := L.start _ _ _ _ _ d
  refine can_down (L.count s) (can_down a₁ ?_)
  refine can_calm0 (calm_sec' _ _) fun _ s₂ c₂ k₂ _ => ?_
  have len : (if t.attempts = 0 then t.partyList.erase j else []).length * 1 = if t.attempts = 0 then 2 else 0 := by
    split_ifs
    · rw [S.olds, List.length_erase_of_mem (by simp), sorted]; rfl
    · rfl
  erw [tg]
  refine can_calm (calm_mapM (n := 1) (V := fun i (x : Sit × Bytes × ℕ) _ => x.1 = i ∧ x.2.1.length = 1568) (fun _ _ _ _ _ => id) _ fun i _ => ?_)
    (by rw [len]; split_ifs with e; exacts [by have := room e; have := k₂.1; omega, Nat.zero_le _]) fun sent s₃ c₃ k₃ v => ?_
  · have : Tri.committee i = 0 := by rcases sit i with rfl | rfl | rfl <;> rfl
    rw [this, r]
    refine calm_need (by show List.length _ = 1568; erw [key_at ky i]; exact ky.2 i) ?_
    rw [if_neg (notC i)]
    refine calm_bind (n := 1) (m := 0) (calm_sec (.enc _) rfl) ?_
    rintro _ _ ⟨x, ⟨⟩, e⟩
    exact calm_pure fun _ _ => ⟨rfl, e⟩
  rw [len] at k₃
  have tail (s₄) (c₄ : L.core s₄ = L.core s₃) (k₄ : L.Keeps 0 s₃ s₄) : Can L.toLow (down (.sec .nonce) >>= fun nonce =>
      (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM (fun _ => down (.sec .seed)) >>= fun seeds =>
      let c := (L.core s).1.runs.length
      let l : Link Tri := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
      let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
      modify (fun s : Wires Tri => { s with links := s.links ++ [l] }) >>= fun _ => l.put w.links.length (.sent b)) w s₄ (Opened L w s j parts t b z) := by
    obtain ⟨ν, s₅, a₅, c₅, k₅, l₅⟩ : ∃ ν s₅, L.act (.sec .nonce) s₄ ν s₅ ∧ L.core s₅ = L.core s₄ ∧ L.Keeps 0 s₄ s₅ ∧ ν.length = 64 := by
      obtain ⟨ν, s₅, a, b, c, d, e⟩ := L.sec .nonce rfl s₄ (by simp)
      exact ⟨ν, s₅, a, b, ⟨by simpa using c, d⟩, e⟩
    refine can_down a₅ (can_calm0 (calm_mapM0 (V := fun _ x N => N x) (fun _ _ _ _ a v => a _ v) _ fun _ _ => calm_sec .seed rfl)
      fun seeds s₆ c₆ k₆ v₆ => ?_)
    have sd : seeds.length = t.candidates ∧ ∀ x ∈ seeds, L.named s₆ x := ⟨by simpa [rounds k j] using v₆.length_eq.symm, fun x m => by
      obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m
      exact v₆.get (v₆.length_eq ▸ u) u⟩
    refine can_modify (can_put_said Lg _ _ _ k rfl sd nofun fun _ b' op s₇ c₇ k₇ e _ => ?_)
    obtain ⟨eb, go, -, sy⟩ := e b rfl
    refine ⟨_, congrArg (fun x => { w with links := x }) (set_last ..), c₇.trans (c₆.trans (c₅.trans (c₄.trans (c₃.trans (c₂.trans c₁))))), ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eb, go.trans (goes ⟨rfl, fun _ _ _ _ _ m => ?_⟩), l₅, fun z i ne => ?_, ⟨sd.1, fun x m => k₇.2 _ (sd.2 x m)⟩, eb ▸ sy⟩
    · have := (((((show L.Keeps 0 s s₁ from ⟨r₁.ge, n₁⟩).trans k₂).trans k₃).trans k₄).trans k₅).trans (k₆.trans k₇)
      simpa using this
    · rw [S.echo 0 _ _ _ _ _ m, S.olds]; simp
    · rw [if_pos z] at v
      exact lookup_of (V := fun x : Bytes × ℕ => x.1.length = 1568) v i ((List.mem_erase_of_ne ne).2 (by simp [S.olds])) _
  dsimp only
  by_cases e : t.attempts = 0
  · rw [if_pos e]; exact can_calm0 (calm_sec' _ _) fun _ s₄ c₄ k₄ _ => tail s₄ c₄ k₄
  · rw [if_neg e]; exact tail s₃ rfl keeps_refl
theorem start_said (Lg : Long L) {j parts t b z} (nm : Names o h w j parts t) (room : t.attempts = 0 → 2 ≤ L.room s) (d : Does o (.start j t) (L.core s) (.sent b) z) :
    ∃ y w' s', L.Makes (.start j (encode parts)) (w, s) (some y) (w', s') ∧ Opened L w s j parts t b z y w' s' := by
  obtain ⟨ky, r, u⟩ := nm
  show Can L.toLow (startRun kit j (encode parts)) w s (Opened L w s j parts t b z)
  have hl (x p) : (hashOf h x p).length = 64 := List.length_ofFn
  have dec (p : List Bytes) (n : p.length ≤ 8) (v : ∀ x ∈ p, x.length ≤ 512) : decodeParts (encode p) = some p :=
    decode_encode _ ((short_parts n v).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  have ver : version.length = 10 := by decide
  have all : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
    rw [on_zero]; exact Finset.filter_true_of_mem fun i _ => by rcases sit i with rfl | rfl | rfl <;> rfl
  have nums : counted [1, 2, 3] = counted (((univ : Finset Sit).sort (· ≤ ·)).map Tri.point) := by rw [sorted]; rfl
  have de : decodeParts (encode parts) = some parts := by
    rcases u with ⟨rfl, -⟩ | ⟨name, key, keys, n, -, -, -, rfl, -⟩
    exacts [dec _ (by simp [keyTask]) (by simp [keyTask, hl, ver, counted, le]),
      dec _ (by simp [batchTask]) (by simp [batchTask, hl, ver, counted, le, n, Approvals.keyOf])]
  unfold startRun
  refine can_get ?_
  split
  swap
  · rename_i no
    rcases u with ⟨rfl, -⟩ | ⟨name, key, keys, -, -, -, -, rfl, -⟩ <;> exact (no _ _ _ _ _ _ _ de).elim
  rename_i ve kind K ro se na more e
  obtain rfl : parts = _ := Option.some.inj (de.symm.trans e)
  obtain ⟨rfl, rfl, rfl⟩ : ve = version ∧ ro = hashOf h "cohort" [rosterOf w.pk] ∧ se = counted [1, 2, 3] := by
    rcases u with ⟨v, -⟩ | ⟨name, key, keys, -, -, -, -, v, -⟩ <;> simp only [keyTask, batchTask, List.cons.injEq] at v <;>
      exact ⟨v.1, v.2.2.2.1, v.2.2.2.2.1⟩
  dsimp only
  split
  swap
  · rename_i no; exact (no 0 (by simp [r])).elim
  rename_i ρ hρ
  obtain rfl : ρ = 0 := by simpa [r] using hρ.symm
  rw [all]
  rcases u with ⟨v, rfl⟩ | ⟨name, key, keys, n, hm, f, a, v, rfl⟩
  · simp only [keyTask, List.cons.injEq, and_true, true_and] at v
    obtain ⟨rfl, rfl, rfl, rfl⟩ := v
    refine can_need ⟨rfl, rfl, on_zero.symm, nums⟩ (can_need rfl (rest_said Lg (.inl rfl) ky r ?_ room d))
    simp [at', Task.rounds, Field.senders, Field.targets, Task.attempts, Task.partyList, Task.parties, on_zero]
  · simp only [batchTask, List.cons.injEq, and_true, true_and] at v
    obtain ⟨rfl, rfl, rfl, rfl⟩ := v
    have f' : w.stored.find? (fun y => y.2.1 = na ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j)) = some (j, na, key, keys) := by
      rw [← f]; exact List.find?_congr fun x m => by simp [a x m, hm]
    rw [f']
    refine can_calm0 (calm_keyHash _) fun y s₁ c₁ k₁ e => can_need ⟨nums, e.symm⟩ (can_need rfl ?_)
    refine (rest_said (s := s₁) Lg (.inr ⟨key, hm, rfl⟩) ky r ?_ (fun e => by simp [Task.attempts] at e) (c₁ ▸ d)).mono ?_
    · simp [at', Task.rounds, Field.targets, Task.attempts]
    · rintro _ _ s' ⟨l, v₁, v₂, v₃, v⟩
      exact ⟨l, v₁, v₂, by simpa using k₁.trans v₃, c₁ ▸ v⟩
theorem reply_said (Lg : Long L) : ∀ (t : MoulinMajority.Task Tri) B ν ct parts (f : Sit → ℕ) c j n l (Q : Response Tri → GameState Tri → Prop), Seeds (L.named s) l →
  (t = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ t = .batch univ key 4) → (∀ i, (ν i).length = 64) →
  w.links[c]? = some l → Waits t ν B h parts j n l → l.isOpen → l.last = B n j →
  (n = 0 → ∀ i, ∃ l' ∈ w.links.find? fun x => x.party = i ∧ ν i = x.nonce, l'.first = f i ∧
    (t.attempts = 0 → l'.parts = parts ∧ (i ≠ j → (l'.sent j).1 = ct i j ∧ (ct i j).length = 1568))) →
  (∀ l' s₁, Waits t ν B h parts j (n + 1) l' → l'.runBelow = l.runBelow → l'.seeds = l.seeds → (n = 0 → Marked L s₁ l') →
    L.core s₁ = L.core s → ∃ said s₂,
    L.act (.step l' (heard t (at' t n) (B n) ν (ridOf ν h parts) (if n = 0 then some f else none)) ⟨fun _ => none, handOf t (at' t n) (B n) j, ∅⟩)
      s₁ said s₂ ∧ L.Keeps 0 s₁ s₂ ∧ Q said (L.core s₂)) →
  ∃ y w' s' said l', L.Makes (.reply c (commonOf t (at' t n) (B n) ν) (privateOf t (at' t n) (B n) ct j)) (w, s) (some y) (w', s') ∧
    L.Keeps 0 s s' ∧ Q said (L.core s') ∧ w'.pk = w.pk ∧ w'.committees = w.committees ∧ w'.links = w.links.set c l' ∧
    Waits t ν B h parts j (n + 1) l' ∧ l'.first = l.first ∧ l'.sent = l.sent ∧ l'.seeds = l.seeds ∧
    l'.runBelow = (if (L.core s).2.runs.length < (L.core s').2.runs.length then .inr (L.core s).2.runs.length else l.runBelow) ∧
    ((∀ b, said = .sent b → (l'.last = b ∧ l'.isOpen) ∧ Reads l' b y ∧ Said t (n + 1) (ν j) (ct j) b j y) ∧ (said = .quiet → y = [])) ∧ (if n = 0 then ∀ i ∈ t.partners j, L.named s' (l'.runs i) else l'.runs = l.runs) ∧
    w'.stored = (if (L.core s).2.stored.length < (L.core s').2.stored.length then
      ((pubs (L.core s')).take 1).map fun y => (j, l'.digest, y.2, l'.keys) else []) ++ w.stored := by
  intro t B ν ct parts f c j n l Q sd ht hν hl W op last mate step
  have S := shape ht
  obtain ⟨rfl, rfl, rfl, rfl, w1, w2, w3, w4⟩ := W
  have fe (l' : Link Tri) (a : l'.task = l.task) (b : l'.attempts = 0) : l'.fields = at' l.task l'.n := by simp [Link.fields, a, b, at']
  set F := at' l.task l.n with hF
  set x := cutOf l.task F (B l.n) ν ct l.party with hx
  set common := commonOf l.task F (B l.n) ν
  have caps (n0 : l.n = 0) (f) (m : f ∈ F) (i) (u : i ∈ f.sources l.task l.party) : (∃ a a', f = .ciphertexts a a') ∧ (ct i l.party).length = 1568 ∧
      ∃ b ∈ w.links.find? fun y => y.party = i ∧ ν i = y.nonce, b.parts = l.parts ∧ (b.sent l.party).1 = ct i l.party := by
    obtain ⟨a, b, e⟩ := S.caps f (n0 ▸ m) _ _ u
    obtain ⟨l', m', -, v⟩ := mate n0 i
    exact ⟨e, ((v a).2 b).2, l', m', (v a).1, ((v a).2 b).1⟩
  have cut : l.cut common (privateOf l.task F (B l.n) ct l.party) = some x := cut_eq rfl (fe l rfl w1) hν fun a a' i m u => by
    rcases Nat.eq_zero_or_eq_succ_pred l.n with e | e
    exacts [(caps e _ m i u).2.1, ((S.late _ _ (by rw [hF, e] at m; exact m)).2 _ _ rfl).elim]
  let Post (y : Bytes) (w' : Wires Tri) (s' : σ) : Prop := ∃ said l', L.Keeps 0 s s' ∧ Q said (L.core s') ∧ w'.pk = w.pk ∧ w'.committees = w.committees ∧
    w'.links = w.links.set c l' ∧ Waits l.task ν B h l.parts l.party (l.n + 1) l' ∧ l'.first = l.first ∧ l'.sent = l.sent ∧ l'.seeds = l.seeds ∧
    l'.runBelow = (if (L.core s).2.runs.length < (L.core s').2.runs.length then .inr (L.core s).2.runs.length else l.runBelow) ∧
    ((∀ b, said = .sent b → (l'.last = b ∧ l'.isOpen) ∧ Reads l' b y ∧ Said l.task (l.n + 1) (ν l.party) (ct l.party) b l.party y) ∧ (said = .quiet → y = [])) ∧ (if l.n = 0 then ∀ i ∈ l.task.partners l.party, L.named s' (l'.runs i) else l'.runs = l.runs) ∧
    w'.stored = (if (L.core s).2.stored.length < (L.core s').2.stored.length then
      ((pubs (L.core s')).take 1).map fun y => (l.party, l'.digest, y.2, l'.keys) else []) ++ w.stored
  suffices Can L.toLow (act kit (.reply c common (privateOf l.task F (B l.n) ct l.party))) w s Post from
    let ⟨y, w', s', p, said, l', q⟩ := this; ⟨y, w', s', said, l', p, q⟩
  let w₀ : Wires Tri := { w with links := w.links.set c { l with isOpen := false } }
  have stepped (l₁ : Link Tri) (s₁) (W : Waits l.task ν B h l.parts l.party (l.n + 1) l₁) (e1 : l₁.runBelow = l.runBelow) (e2 : l₁.seeds = l.seeds)
      (e3 : l₁.first = l.first) (e4 : l₁.sent = l.sent) (e5 : l₁.last = l.last)
      (e6 : if l.n = 0 then ∀ i ∈ l.task.partners l.party, L.named s₁ (l₁.runs i) else l₁.runs = l.runs)
      (mk : l.n = 0 → Marked L s₁ l₁) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) :
      Can L.toLow (stepping l.task c x w common ∅ l₁ 0) w₀ s₁ Post := by
    have r : l₁.common x w 0 common = heard l.task F (B l.n) ν (ridOf ν h l.parts) (if l.n = 0 then some f else none) := by
      refine heard_eq W.2.1 (W.2.2.2.2.2.2.2 (by omega)).1 ?_ S.plain
      rcases e : l.n with _ | k
      · exact ⟨W.2.2.2.1.trans (by rw [e]), by rw [hF, e]; exact S.first, fun i => (mate e i).imp fun _ v => ⟨v.1, v.2.1⟩⟩
      · exact ⟨by rw [W.2.2.2.1]; omega, fun m => (S.late k _ (e ▸ m)).1 rfl⟩
    have hd : (primed x w common l₁ 0).received x = handOf l.task F (B l.n) l.party := by
      have := handed_eq (l := primed x w common l₁ 0) (F := F) (b := B l.n) (ν := ν) (ct := ct) W.2.1
        (by show l₁.last = B l.n l₁.party; rw [e5, last, W.1]) S.plain
      rwa [show (primed x w common l₁ 0).party = l.party from W.1] at this
    obtain ⟨said, s₂, a, k₂, q⟩ := step (primed x w common l₁ 0) s₁ W e1 e2 mk cs
    have au : l₁.n = 3 → (primed x w common l₁ 0).audited = range l.task.attempts := fun e => by simp only [primed, if_pos e, r]; rfl
    unfold stepping
    dsimp only
    rw [r, hd]
    obtain ⟨before, b0, b1, b2⟩ := L.look s₁
    obtain ⟨now, n0, n1, n2⟩ := L.look s₂
    refine can_down b0 (can_down a (can_down n0 ?_))
    generalize heard l.task F (B l.n) ν (ridOf ν h l.parts) (if l.n = 0 then some f else none) = r
    have put (w₁ : Wires Tri) (a1 : w₁.pk = w.pk) (a2 : w₁.committees = w.committees) (a3 : w₁.links = w₀.links)
        (a4 : w₁.stored = (if (L.core s).2.stored.length < (L.core s₂).2.stored.length then
          ((pubs (L.core s₂)).take 1).map fun y => (l.party, l₁.digest, y.2, l₁.keys) else []) ++ w.stored) :
        Can L.toLow ((after' l.task (primed x w common l₁ 0) r before.1 now.1).put c said) w₁ s₂ Post := by
      rw [after'_plain S.plain]
      refine can_put_said Lg _ _ _ (W.2.1.symm ▸ ht : Script.Kind l₁.task) W.2.2.2.2.1 ⟨e2 ▸ sd.1.trans (congrArg _ W.2.1.symm), fun z m => (k.trans k₂).2 _ (sd.2 z (e2 ▸ m))⟩
        (fun e => (au e).trans (congrArg (range ·.attempts) W.2.1.symm)) fun y b op' s₃ c₃ k₃ v v' => ⟨said, { plainAfter l.task (primed x w common l₁ 0) r before.1 now.1 with last := b, isOpen := op' },
        (k.trans k₂).trans k₃, c₃ ▸ q, a1, a2, by rw [a3]; exact List.set_set .., W, e3, e4, e2,
        ?_, ⟨fun b' e => ⟨⟨(v b' e).1, (v b' e).2.1.trans (goes ⟨W.2.2.2.2.1, fun _ _ _ _ _ m => ?_⟩)⟩, (v b' e).1 ▸ (v b' e).2.2.1, ?_⟩, v'⟩, ?_, c₃ ▸ a4⟩
      · rw [c₃, ← n1, ← cs, ← b1, ← e1]; rfl
      · rw [fe (plainAfter l.task (primed x w common l₁ 0) r before.1 now.1) W.2.1 W.2.2.2.2.1] at m; rw [S.echo _ _ _ _ _ _ m, S.olds]; simp
      · have : Said l₁.task l₁.n _ _ b l₁.party y := (v b' e).2.2.2
        rw [W.2.1, W.2.2.2.1, W.1, (v b' e).1] at this
        exact this.late ht
      · split_ifs at e6 ⊢
        exacts [fun i m => k₃.2 _ (k₂.2 _ (e6 i m)), e6]
    have len (z : GameState Tri) : (pubs z).length = z.2.stored.length := by simp [pubs]
    by_cases g : before.2.length < now.2.length
    · rw [if_pos g]
      rw [b2, n2, len, len, cs] at g
      exact can_modify (put _ rfl rfl rfl (by rw [if_pos g, ← n2, ← W.1]; rfl))
    · rw [if_neg g]
      rw [b2, n2, len, len, cs] at g
      exact put _ rfl rfl rfl (by rw [if_neg g]; rfl)
  have audit (rid) (l₁ : Link Tri) (s₁) (W : Waits l.task ν B h l.parts l.party (l.n + 1) l₁) (e1 : l₁.runBelow = l.runBelow) (e2 : l₁.seeds = l.seeds)
      (e3 : l₁.first = l.first) (e4 : l₁.sent = l.sent) (e5 : l₁.last = l.last)
      (e6 : if l.n = 0 then ∀ i ∈ l.task.partners l.party, L.named s₁ (l₁.runs i) else l₁.runs = l.runs)
      (mk : l.n = 0 → Marked L s₁ l₁) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) :
      Can L.toLow (auditing l.task c x w common ∅ rid l₁) w₀ s₁ Post := by
    unfold auditing
    split_ifs with hA
    · refine can_calm0 (calm_sec (.ask (.g ..)) rfl) fun a s₂ c₂ k₂ v => ?_
      rw [v rfl]
      refine stepped l₁ s₂ W e1 e2 e3 e4 e5 ?_ (fun h0 => absurd hA.1 (by rw [W.2.2.2.1, h0]; decide)) (k.trans k₂) (c₂.trans cs)
      split_ifs at e6 ⊢
      exacts [fun i m => k₂.2 _ (e6 i m), e6]
    · exact stepped l₁ s₁ W e1 e2 e3 e4 e5 e6 mk k cs
  have test (s₁) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) : Can L.toLow (testing kit c x w common l) w₀ s₁ Post := by
    unfold testing
    refine can_calm0 (calm_spoiled l) fun bad s₂ c₂ k₂ e => ?_
    subst e
    by_cases n0 : l.n = 0
    · have fst : First l.task F := by rw [hF, n0]; exact S.first
      have by' (i) : x.bytes i = ν i := by simp only [hx, Cut.bytes, (listed_first fst l.party i).1, Option.elim]
      rw [if_pos n0, funext by', S.olds, S.news, List.append_nil]
      refine can_calm0 (calm_hash _ _) fun rid s₃ c₃ k₃ e => ?_
      subst e
      unfold viewing
      refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ k₄ e => ?_
      dsimp only
      rw [if_pos (by omega)]
      refine can_calm2 (calm_keyed2 S.new fun y m => ?_) ?_
      · obtain ⟨a, b, e⟩ := mem_ps.1 m
        obtain ⟨⟨_, _, e'⟩, u, v⟩ := caps n0 _ a _ b
        rw [e, e']
        exact ⟨u, by simpa only [Cut.peerLink, by', pieceAt] using v⟩
      rintro _ s₅ c₅ k₅ ⟨keys, runs, rfl, v⟩
      refine audit _ _ s₅ ⟨rfl, rfl, rfl, rfl, w1, w2, w3, fun _ => ⟨rfl, ?_, rfl⟩⟩ rfl rfl rfl rfl rfl (by rw [if_pos n0]; exact fun i m => (v i m).1) (fun _ => v)
        ((((k.trans k₂).trans k₃).trans k₄).trans k₅) (c₅.trans (c₄.trans (c₃.trans (c₂.trans cs))))
      show dg = _
      rw [e, if_pos n0, dgOf, show dgOf l.task ν B h l.parts l.n = ridOf ν h l.parts by rw [n0]; rfl]; rfl
    · rw [if_neg n0]
      obtain ⟨a1, a2, a3⟩ := w4 (by omega)
      show Can L.toLow (viewing kit c x w common ∅ l l.sid) w₀ s₂ Post
      unfold viewing
      refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ k₄ e => ?_
      dsimp only
      rw [if_neg (by omega)]
      refine audit _ _ s₄ ⟨rfl, rfl, rfl, rfl, w1, w2, w3, fun _ => ⟨a1, ?_, a3⟩⟩ rfl rfl rfl rfl rfl (by rw [if_neg n0]) (fun h0 => absurd h0 n0)
        ((k.trans k₂).trans k₄) (c₄.trans (c₂.trans cs))
      show dg = _
      rw [e, if_neg n0, dgOf, ← hF, a2]
  refine can_get ?_
  rw [hl]
  dsimp only
  rw [reply_eq]
  refine can_get (can_need op (can_modify ?_))
  rw [cut]
  dsimp only [Option.elim]
  rcases e : x.listed l.party with _ | y
  · exact test s keeps_refl rfl
  have own : Walk.Calm L.toLow 0 (l.entry l.last y.1) fun v _ => v = y.2 := by
    rw [hx, listed_eq] at e
    obtain ⟨g, m, rfl⟩ := Option.map_eq_some_iff.1 e
    have m := List.find?_some m
    have m := (of_decide_eq_true m).1
    cases g <;> simp [isList] at m <;> exact calm_pure fun _ => by simp [bytesAt, w3, last]
  exact can_calm0 own fun v s₁ c₁ k₁ e => can_need e.symm (test s₁ k₁ c₁)
theorem step_said {S : Sc} {L : Low2 σ S.g h} (Lg : Long L) {ν ct parts f c} (F : Fit ν parts f c L) {n D j w s} (u : n < passAt S.t + S.N) (hj : j ∉ D)
    (m : Mid ν ct parts f c L n D w s) (sd : ∀ l ∈ w.links[c j]?, Seeds (L.named s) l) :
    ∃ y w' s' l', L.Makes (move ν ct c S n j) (w, s) (some y) (w', s') ∧ Mid ν ct parts f c L n (insert j D) w' s' ∧ L.Keeps 0 s s' ∧ w'.pk = w.pk ∧
      w'.committees = w.committees ∧ w'.links = w.links.set (c j) l' ∧ (L.core s).2.reports ⊆ (L.core s').2.reports ∧
      w'.stored = (if passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) then [(j, dgOf S.t ν S.B h parts (n + 1), S.key, l'.keys)] else []) ++ w.stored ∧
      Waits S.t ν S.B h parts j (n + 1) l' ∧ (n + 1 ≠ passAt S.t + S.N → Reads l' (S.B (n + 1) j) y) ∧ Seeds (L.named s') l' ∧
      if n + 1 = passAt S.t + S.N then y = [] else Said S.t (n + 1) (ν j) (ct j) (S.B (n + 1) j) j y := by
  obtain ⟨mt, b, A, inj, q⟩ := m
  obtain ⟨ru, l, hl, w₁, a₁, o₁, s₁⟩ := q j
  rw [lvl_out hj] at w₁ o₁ ru
  have lt := (List.getElem?_eq_some_iff.1 hl).1
  let z := L.core s
  let Q (y : Response Tri) (z' : GameState Tri) : Prop := y = (if n + 1 = passAt S.t + S.N then .quiet else .sent (S.B (n + 1) j)) ∧ S.Base z' ∧
    Still' S (A j) z z' ∧ S.RunAt z' j (n + 1) (if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else A j) ∧
    z'.2.stored = (if passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t) then [(j, S.key, S.v j)] else []) ++ z.2.stored
  obtain ⟨y, w', s', said, l', mk, kp, ⟨e₁, b', st, ru', rc⟩, e₂, e₃, e₄, w₂, f₂, s₂, d₂, a₂, ⟨o₂, o₃⟩, -, e₅⟩ :=
    reply_said Lg S.t S.B ν ct parts f (c j) j n l Q (sd l hl) F.task F.nonce hl w₁ (o₁ u.ne).1 (o₁ u.ne).2
      (fun _ i => (mt i).imp fun x v => ⟨v.1, v.2.1, fun t0 => ⟨(v.2.2 t0).1, (v.2.2 t0).2 j⟩⟩) fun l' s₂ w' a' d' mk c' => by
      rw [← F.got]
      have n1 : l'.n = n + 1 := w'.2.2.2.1
      rcases e : A j with x | x <;> rw [e] at ru a₁
      · obtain ⟨z', sp, b', st, rc, r⟩ := early_step F.ok b ru
        have lo : n < passAt S.t := ru.1
        obtain ⟨m', a, cm, kp⟩ := F.early l' (S.r n) (S.mine n j) s₂ x _ z' (a'.trans a₁) w'.2.1 (fun t => d'.trans (s₁ t)) (w'.2.2.2.2.2.2.2 (by omega)).1
          (fun h1 => mk (by omega)) (by rw [c', n1, w'.1, if_congr (Q := n = 0) (by omega) rfl rfl]; exact sp)
        exact ⟨_, m', a, kp, (if_neg (by have := F.ok.pos; omega)).symm, cm ▸ b', cm ▸ e ▸ st, cm ▸ e ▸ r, by rw [cm, rc, if_neg (by omega)]; rfl⟩
      · obtain ⟨z', sp, b', st, ln, rc, r⟩ := late_step F.ok u b ru
        obtain ⟨m', a, cm, kp⟩ := F.next l' (S.r n) (S.mine n j) s₂ x _ z' (a'.trans a₁) (c' ▸ sp)
        exact ⟨_, m', a, kp, rfl, cm ▸ b', cm ▸ e ▸ st, by rw [cm, ln, if_neg (lt_irrefl _), e]; exact r, by rw [cm, rc]; simp only [ru.1, true_and]; rfl⟩
  set a := if z.2.runs.length < (L.core s').2.runs.length then Sum.inr z.2.runs.length else A j with ha
  refine ⟨y, w', s', l', mk, ⟨fun i => ?_, b', update A j a, ?_, fun i => ?_⟩, kp, e₂, e₃, e₄, st.reports, ?_, w₂,
    fun nq => (o₂ _ (e₁.trans (if_neg nq))).2.1, ⟨by rw [d₂, (sd l hl).1, w₂.2.1, w₁.2.1], fun x m => kp.2 _ ((sd l hl).2 x (d₂ ▸ m))⟩,
    by split_ifs with nq; exacts [o₃ (e₁.trans (if_pos nq)), (o₂ _ (e₁.trans (if_neg nq))).2.2]⟩
  · obtain ⟨x, hx, v⟩ := mt i
    have fs := fun e => find_set (l' := l') e hl (Option.mem_def.1 hx)
    obtain ⟨x', hx', cx⟩ := fs (by simp only [w₂.1, w₁.1, w₂.2.2.2.2.2.2.1, w₁.2.2.2.2.2.2.1])
    refine ⟨x', e₄ ▸ hx', ?_⟩
    rcases cx with rfl | ⟨rfl, rfl⟩
    exacts [v, ⟨f₂.trans v.1, fun t0 => ⟨w₂.2.2.1, s₂ ▸ (v.2 t0).2⟩⟩]
  · have new (i) (e : A i = .inr z.2.runs.length) : False := by
      have := (q i).1; rw [e] at this
      obtain ⟨-, -, -, -, x, hx, -⟩ := this
      exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hx).1
    rw [ha]; split_ifs
    · intro a b e
      by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
      exacts [(new _ e.symm).elim, (new _ e).elim, inj e]
    · rwa [update_eq_self]
  · by_cases e : i = j
    · subst e
      rw [lvl_self, update_self]
      exact ⟨ru', l', by rw [e₄]; exact List.getElem?_set_self lt, w₂, by rw [a₂, a₁], fun nq => (o₂ _ (e₁.trans (if_neg nq))).1.symm,
        fun t0 => d₂.trans (s₁ t0)⟩
    · obtain ⟨r, x, hx, v⟩ := q i
      rw [lvl_other e, update_of_ne e]
      exact ⟨r.frame st (inj.ne (Ne.symm e)), x, by rw [e₄, List.getElem?_set_ne (F.apart.ne (Ne.symm e))]; exact hx, v⟩
  · rw [e₅]; congr 1
    by_cases c₁ : passAt S.t ≤ n ∧ S.sto = some (n + 1 - passAt S.t)
    · rw [if_pos c₁] at rc ⊢; rw [if_pos (by simp [rc, z])]; simp [pubs, rc, (w₂.2.2.2.2.2.2.2 (by omega)).2.1]
    · rw [if_neg c₁] at rc ⊢; rw [if_neg (by simp [rc, z])]
end Refine.Moulin.Honest
