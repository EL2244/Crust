import MoulinHelped.Witness.OnBytes.RunWalkReply
import MoulinHelped.Witness.SigningOnBytes.Calm
open MoulinHelped.Approvals MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteMove.Run.Walk
open MoulinHelped.Approvals (Path Does hashOf)
open MoulinHelped.ByteBlame.Road (reply_eq testing viewing auditing stepping primed after' isList)
open MoulinHelped.Linking.Keep (mem_getD)

section
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low σ o h} {w : Wires Tri} {s : σ}
def Reads (l : Link Tri) (b : Message Tri) (y : Bytes) : Prop :=
  (∀ name a t' f m, l.fields = [.echo name a t' f m] → l.party ∈ a → 32 * (t'.erase l.party).length ≤ y.length) ∧
  ∀ a f, l.fields = [.toCoordinator a f] → l.party ∈ a → y = pack f b.toCoordinator
theorem calm_message2 (l : Link Tri) (b : Message Tri) : Walk.Calm L 0 (l.message b) fun y _ => Reads l b y := by
  by_cases c : ∃ name a t' f m, l.fields = [.echo name a t' f m] ∧ l.party ∈ a
  · obtain ⟨name, a, t', f, m, e, u⟩ := c
    unfold Link.message
    rw [e, List.filter_cons_of_pos (by exact decide_eq_true u), List.filter_nil, List.mapM_cons]
    refine calm_map (calm_bind0 (V := fun y _ => 32 * (t'.erase l.party).length ≤ y.length) (calm_bind0 (calm_entry _ _ _) fun x _ _ => calm_map
      ((calm_mapM0 (V := fun _ y _ => y = zeros 32) (fun _ _ _ _ _ v => v) _ fun _ _ => calm_sec (.tag ..) rfl).mono fun y _ v _ _ _ => ?_))
      fun y _ v => calm_pure fun _ _ _ _ => ⟨fun _ _ _ _ _ e' _ => ?_, fun _ _ e' => by rw [e] at e'; cases e'⟩)
    · have : ∀ {l : List Sit} {y : List Bytes}, List.Forall₂ (fun _ y => y = zeros 32) l y → y.flatten.length = 32 * l.length := by
        intro l y v; induction v <;> simp_all [zeros]; omega
      rw [List.length_append, this v]; exact Nat.le_add_left ..
    · rw [e] at e'; cases e'; simpa using v
  by_cases c' : ∃ a f, l.fields = [.toCoordinator a f] ∧ l.party ∈ a
  · obtain ⟨a, f, e, u⟩ := c'
    unfold Link.message
    rw [e, List.filter_cons_of_pos (by exact decide_eq_true u), List.filter_nil]
    exact calm_pure fun _ => ⟨fun _ _ _ _ _ e' => (by rw [e] at e'; cases e'), fun _ _ e' _ => by rw [e] at e'; cases e'; simp⟩
  exact (calm_message l b).mono fun _ _ _ => ⟨fun _ _ _ _ _ e u => (c ⟨_, _, _, _, _, e, u⟩).elim, fun _ _ e u => (c' ⟨_, _, e, u⟩).elim⟩
def Last (l : Link Tri) : Bool :=
  l.fields.any fun
    | .echo name _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ name = "locked") | .toCoordinator .. => l.attempts ≠ 0
    | .sum .. => if l.fast then l.n = l.start + 3 else if l.task.receivers = ∅ then l.n = 19 ∧ l.task.attempts ≠ 0 else l.party ∈ l.task.parties | _ => false
theorem can_put2 {P : Bytes → Wires Tri → σ → Prop} (l : Link Tri) (c : ℕ) (x : Response Tri)
    (go : ∀ y b op s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → (∀ b', x = .sent b' → b = b' ∧ op = !Last l ∧ Reads l b y) →
      P y { w with links := w.links.set c { l with last := b, isOpen := op } } s₁) : Can L (l.put c x) w s P := by
  cases x with
  | sent b => exact can_modify ((calm_message2 l b).can fun y s₁ a k v => go y b _ s₁ a k fun _ e => by
      cases e; refine ⟨rfl, congrArg (!·) (congrArg l.fields.any (funext fun f => ?_)), v⟩; cases f <;> rfl)
  | _ => exact can_modify (can_pure (go _ l.last false s rfl keeps_refl fun _ e => by cases e))
theorem goes {l : Link Tri} (g : Goes l) : (!Last l) = true := by
  rw [Bool.not_eq_true', Last, List.any_eq_false]
  intro f m
  cases f <;> simp [g.1, g.2.2.1, g.2.2.2.1]
  · exact g.2.2.2.2
  · exact fun h => absurd (g.2.1 _ _ _ _ _ m) h
end
def Always2 (p : (σ : Type) → (o : Oracles) → (h : Bytes → Dig) → Low2 σ o h → Wires Tri → σ → Prop) : Prop := ∀ σ o h L w s, p σ o h L w s
def Replies2 : Prop := Always2 fun _ _ h L w s => ∀ (t : Task Tri) B ν ct parts (f : Sit → ℕ) c j n l (Q : Response Tri → GameState Tri → Prop),
  (t = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ t = .batch univ key 4) → (∀ i, (ν i).length = 64) →
  w.links[c]? = some l → Waits t ν B h parts j n l → l.isOpen → l.last = B n j →
  (∀ (l₀ : Link Tri) s₀ x, l₀.task = t → t.attempts ≠ 0 → l₀.sid = ridOf ν h parts → l₀.ctx = hashOf h "mask" x →
    ∃ s₁, L.act (.owed l₀) s₀ 0 s₁ ∧ L.core s₁ = L.core s₀ ∧ L.Keeps 0 s₀ s₁) →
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
    ((∀ b, said = .sent b → t.attempts = 0 ∨ n + 1 ≠ 19 → (l'.last = b ∧ l'.isOpen) ∧ Reads l' b y) ∧
      (t.attempts ≠ 0 → n + 1 = 19 → l'.owed = 0 ∧ l'.masked = decoded t (listOf t (at' t n) (B n)))) ∧ (if n = 0 then ∀ i ∈ t.partners j, L.named s' (l'.runs i) else l'.runs = l.runs) ∧
    w'.stored = (if (L.core s).2.stored.length < (L.core s').2.stored.length then
      ((pubs (L.core s')).take 1).map fun y => (j, l'.digest, y.2, l'.keys) else []) ++ w.stored

theorem replies2 : Replies2 := by
  intro σ o h L w s t B ν ct parts f c j n l Q ht hν hl W op last owe mate step
  have S := shape ht
  obtain ⟨rfl, rfl, rfl, rfl, w1, w2, w3, w4, w5⟩ := W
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
    ((∀ b, said = .sent b → l.task.attempts = 0 ∨ l.n + 1 ≠ 19 → (l'.last = b ∧ l'.isOpen) ∧ Reads l' b y) ∧
      (l.task.attempts ≠ 0 → l.n + 1 = 19 → l'.owed = 0 ∧ l'.masked = decoded l.task (listOf l.task F (B l.n)))) ∧ (if l.n = 0 then ∀ i ∈ l.task.partners l.party, L.named s' (l'.runs i) else l'.runs = l.runs) ∧
    w'.stored = (if (L.core s).2.stored.length < (L.core s').2.stored.length then
      ((pubs (L.core s')).take 1).map fun y => (l.party, l'.digest, y.2, l'.keys) else []) ++ w.stored
  suffices Can L.toLow (act kit (.reply c common (privateOf l.task F (B l.n) ct l.party))) w s Post from
    let ⟨y, w', s', p, said, l', q⟩ := this; ⟨y, w', s', said, l', p, q⟩
  let w₀ : Wires Tri := { w with links := w.links.set c { l with isOpen := false } }
  have stepped (l₁ : Link Tri) (s₁) (W : Waits l.task ν B h l.parts l.party (l.n + 1) l₁) (e1 : l₁.runBelow = l.runBelow) (e2 : l₁.seeds = l.seeds)
      (e3 : l₁.first = l.first) (e4 : l₁.sent = l.sent) (e5 : l₁.last = l.last)
      (e6 : if l.n = 0 then ∀ i ∈ l.task.partners l.party, L.named s₁ (l₁.runs i) else l₁.runs = l.runs)
      (mk : l.n = 0 → Marked L s₁ l₁) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) :
      Can L.toLow (stepping l.task c x w common ∅ none l₁ 0) w₀ s₁ Post := by
    have r : l₁.common x w 0 common = heard l.task F (B l.n) ν (ridOf ν h l.parts) (if l.n = 0 then some f else none) := by
      refine heard_eq W.2.1 (W.2.2.2.2.2.2.2.1 (by omega)).1 ?_ S.plain
      rcases e : l.n with _ | k
      · exact ⟨W.2.2.2.1.trans (by rw [e]), by rw [hF, e]; exact S.first, fun i => (mate e i).imp fun _ v => ⟨v.1, v.2.1⟩⟩
      · exact ⟨by rw [W.2.2.2.1]; omega, fun m => (S.late k _ (e ▸ m)).1 rfl⟩
    have hd : (primed x w common l₁ 0).received x = handOf l.task F (B l.n) l.party := by
      have := handed_eq (l := primed x w common l₁ 0) (F := F) (b := B l.n) (ν := ν) (ct := ct) W.2.1
        (by show l₁.last = B l.n l₁.party; rw [e5, last, W.1]) S.plain
      rwa [show (primed x w common l₁ 0).party = l.party from W.1] at this
    suffices go : ∀ (cx : Bytes) (ow : MoulinMajority.Vals) s₀, L.core s₀ = L.core s₁ → L.Keeps 0 s₁ s₀ → (l.n = 0 → Marked L s₀ l₁) → (l.task.attempts ≠ 0 → l.n + 1 = 19 → ow = 0) →
        Can L.toLow (Road.stepped l.task c x ∅ none ({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri) (l₁.common x w 0 common)) w₀ s₀ Post by
      unfold stepping
      dsimp only
      by_cases u : (primed x w common l₁ 0).n = 19 ∧ (primed x w common l₁ 0).attempts = 0 ∧ (primed x w common l₁ 0).task.attempts ≠ 0
      · rw [Link.owing, if_pos u]
        dsimp only
        rw [LawfulMonad.bind_assoc]
        refine can_calm0 (calm_hash _ _) fun cx s₃ c₃ k₃ e₃ => ?_
        obtain ⟨s₄, a₄, c₄, k₄⟩ := owe { primed x w common l₁ 0 with ctx := cx } s₃ _ W.2.1 (W.2.1 ▸ u.2.2) (W.2.2.2.2.2.2.2.1 (by omega)).1 e₃
        rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
        refine can_down a₄ ?_
        rw [pure_bind]
        exact go cx 0 s₄ (c₄.trans c₃) (k₃.trans k₄) (fun n0 => by have := W.2.2.2.1; have : l₁.n = 19 := u.1; omega) fun _ _ => rfl
      · rw [Road.owing_none _ u (.inr W.2.2.2.2.1), pure_bind]
        exact go _ _ s₁ rfl keeps_refl mk fun a b => (u ⟨W.2.2.2.1.trans b, W.2.2.2.2.1, W.2.1 ▸ a⟩).elim
    intro cx ow s₀ c₀ k₀ mk ow0
    replace cs := c₀.trans cs
    replace k := k.trans k₀
    replace e6 : if l.n = 0 then ∀ i ∈ l.task.partners l.party, L.named s₀ (l₁.runs i) else l₁.runs = l.runs := by
      split_ifs at e6 ⊢
      exacts [fun i m => k₀.2 _ (e6 i m), e6]
    obtain ⟨said, s₂, a, k₂, q⟩ := step ({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri) s₀ W e1 e2 mk cs
    have dn (hc : l.task.attempts = 0 ∨ l.n + 1 ≠ 19) : ({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri).deposits said = said :=
      Road.deposits_none (l := { primed x w common l₁ 0 with ctx := cx, owed := ow }) (fun u => hc.elim (fun h0 => u.2.2 (show l₁.task.attempts = 0 by rw [W.2.1]; exact h0))
        fun h => h (W.2.2.2.1.symm.trans u.1)) said
    have ms (a : l.task.attempts ≠ 0) (b : l.n + 1 = 19) : (primed x w common l₁ 0).masked = decoded l.task (listOf l.task F (B l.n)) := by
      simp only [primed]; rw [if_pos ⟨W.2.2.2.1.trans b, W.2.2.2.2.1, W.2.1 ▸ a⟩, r, W.2.1]; rfl
    unfold Road.stepped
    rw [r, show ({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri).received x = _ from hd, marked]
    obtain ⟨before, b0, b1, b2⟩ := L.look s₀
    obtain ⟨now, n0, n1, n2⟩ := L.look s₂
    refine can_down b0 (can_down a (can_down n0 ?_))
    generalize heard l.task F (B l.n) ν (ridOf ν h l.parts) (if l.n = 0 then some f else none) = r
    have put (w₁ : Wires Tri) (a1 : w₁.pk = w.pk) (a2 : w₁.committees = w.committees) (a3 : w₁.links = w₀.links)
        (a4 : w₁.stored = (if (L.core s).2.stored.length < (L.core s₂).2.stored.length then
          ((pubs (L.core s₂)).take 1).map fun y => (l.party, l₁.digest, y.2, l₁.keys) else []) ++ w.stored) :
        Can L.toLow ((after' l.task ({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri) r before.1 now.1).put c (({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri).deposits said)) w₁ s₂ Post := by
      rw [after'_plain S.plain]
      refine can_put2 _ _ _ fun y b op' s₃ c₃ k₃ v => ⟨said, { plainAfter l.task ({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri) r before.1 now.1 with last := b, isOpen := op' },
        (k.trans k₂).trans k₃, c₃ ▸ q, a1, a2, by rw [a3]; exact List.set_set .., W, e3, e4, e2,
        ?_, ⟨fun b' e hc => let v := v b' ((dn hc).trans e); ⟨⟨v.1, v.2.1.trans (goes ⟨W.2.2.2.2.1, fun _ _ _ _ _ m => ?_, W.2.2.2.2.2.2.2.2,
          by show l₁.task.receivers = ∅; rw [W.2.1]; exact S.new, fun e19 => ?_⟩)⟩, v.1 ▸ v.2.2⟩, fun a b => ⟨ow0 a b, ms a b⟩⟩, ?_, c₃ ▸ a4⟩
      · rw [c₃, ← n1, ← cs, ← b1, ← e1]; rfl
      · rw [fe (plainAfter l.task ({ primed x w common l₁ 0 with ctx := cx, owed := ow } : Link Tri) r before.1 now.1) W.2.1 W.2.2.2.2.1] at m; rw [S.echo _ _ _ _ _ _ m, S.olds]; simp
      · have n19 : l.n + 1 = 19 := by rw [← W.2.2.2.1]; exact e19
        show l₁.task.attempts = 0
        rw [W.2.1]
        exact hc.resolve_right fun h => h n19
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
      Can L.toLow (auditing l.task c x w common ∅ none rid l₁) w₀ s₁ Post := by
    unfold auditing
    split_ifs with hA
    · refine can_calm0 (calm_sec (.ask (.g ..)) rfl) fun a s₂ c₂ k₂ v => ?_
      rw [v rfl]
      refine stepped l₁ s₂ W e1 e2 e3 e4 e5 ?_ (fun h0 => absurd hA.1 (by rw [W.2.2.2.1, h0]; decide)) (k.trans k₂) (c₂.trans cs)
      split_ifs at e6 ⊢
      exacts [fun i m => k₂.2 _ (e6 i m), e6]
    · exact stepped l₁ s₁ W e1 e2 e3 e4 e5 e6 mk k cs
  have test (s₁) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) : Can L.toLow (Road.testing kit c x w common l) w₀ s₁ Post := by
    unfold Road.testing
    refine can_calm0 (calm_spoiled l) fun bad s₂ c₂ k₂ e => ?_
    subst e
    by_cases n0 : l.n = 0
    · have fst : First l.task F := by rw [hF, n0]; exact S.first
      have by' (i) : x.bytes i = ν i := by simp only [hx, Cut.bytes, (listed_first fst l.party i).1, Option.elim]
      rw [if_pos n0, funext by', S.olds, S.news, List.append_nil]
      refine can_calm0 (calm_hash _ _) fun rid s₃ c₃ k₃ e => ?_
      subst e
      rw [Road.viewing_none (h := .inr w1)]
      unfold Road.sealing
      refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ k₄ e => ?_
      dsimp only
      rw [if_pos (by omega)]
      refine can_calm2 (calm_keyed2 S.new fun y m => ?_) ?_
      · obtain ⟨a, b, e⟩ := mem_ps.1 m
        obtain ⟨⟨_, _, e'⟩, u, v⟩ := caps n0 _ a _ b
        rw [e, e']
        exact ⟨u, by simpa only [Cut.peerLink, by', pieceAt] using v⟩
      rintro _ s₅ c₅ k₅ ⟨keys, runs, rfl, v⟩
      refine audit _ _ s₅ ⟨rfl, rfl, rfl, rfl, w1, w2, w3, fun _ => ⟨rfl, ?_, rfl⟩, w5⟩ rfl rfl rfl rfl rfl (by rw [if_pos n0]; exact fun i m => (v i m).1) (fun _ => v)
        ((((k.trans k₂).trans k₃).trans k₄).trans k₅) (c₅.trans (c₄.trans (c₃.trans (c₂.trans cs))))
      show dg = _
      rw [e, viewed, if_pos n0, dgOf, show dgOf l.task ν B h l.parts l.n = ridOf ν h l.parts by rw [n0]; rfl]; rfl
    · rw [if_neg n0]
      obtain ⟨a1, a2, a3⟩ := w4 (by omega)
      show Can L.toLow (viewing kit c x w common ∅ l l.sid) w₀ s₂ Post
      rw [Road.viewing_none (h := .inr w1)]
      unfold Road.sealing
      refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ k₄ e => ?_
      dsimp only
      rw [if_neg (by omega)]
      refine audit _ _ s₄ ⟨rfl, rfl, rfl, rfl, w1, w2, w3, fun _ => ⟨a1, ?_, a3⟩, w5⟩ rfl rfl rfl rfl rfl (by rw [if_neg n0]) (fun h0 => absurd h0 n0)
        ((k.trans k₂).trans k₄) (c₄.trans (c₂.trans cs))
      show dg = _
      rw [e, viewed, if_neg n0, dgOf, ← hF, a2]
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
end MoulinHelped.ByteMove.Run.Sign
