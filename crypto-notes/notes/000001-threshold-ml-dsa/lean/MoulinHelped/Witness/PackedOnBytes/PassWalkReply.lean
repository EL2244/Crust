import MoulinHelped.Proof.CallWireParts
import MoulinHelped.Witness.PackedOnBytes.PassCut
import MoulinHelped.Witness.PackedOnBytes.PassWalk
open MoulinHelped.Approvals MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Byte
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf)
open MoulinHelped.ByteMove.PkWit.R5.Walk (Can Calm can_get can_need can_modify can_down can_calm0 keeps_refl calm_hash calm_sec calm_filterM calm_map calm_pure First)
open MoulinHelped.ByteBlame.Road (reply_eq testing viewing auditing stepping primed after' isList)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h}

theorem calm_spoiledP (l : Link Tri) {t F b ν ct x given i} :
    R5.Walk.Calm L.toLow 0 (l.spoiled (cutP t F b ν ct x given i)) fun y _ => y = ∅ := by
  unfold Link.spoiled
  refine calm_map ((calm_filterM _ fun ⟨⟨f, j⟩, y⟩ m => ?_).mono fun _ _ e _ _ => by rw [e]; rfl)
  have e := (mem_psP.1 m).2.2
  dsimp only at e ⊢
  split
  · exact calm_map ((calm_sec (.check ..) rfl).mono fun _ _ v _ _ => by rw [v (by rw [e]; rfl)]; rfl)
  · exact calm_map ((calm_sec (.check ..) rfl).mono fun _ _ v _ _ => by
      rw [v (by rw [e]; simp [pieceAtP, R5.Walk.pieceAt, R5.zeros])]; rfl)
  · exact calm_pure fun _ => rfl
theorem listed_firstP {t : Task Tri} {F : List (Field Tri)} {b ν ct x given} (v : First t F) (i j : Sit) :
    (cutP t F b ν ct x given i).listed j = some (.nonces, ν j) := by
  obtain ⟨⟨R, rfl, -⟩, w'⟩ := v
  rw [listed_eqP, List.find?_cons_of_pos (by simpa [isList, Field.senders] using w' j)]; rfl
theorem tP_k (key : KeyInfo) : (tP key).slots ≠ 0 := by simp [Task.slots]
theorem tP_late (key : KeyInfo) (m : ℕ) : ∀ g ∈ at' (tP key) (m + 1), g ≠ Field.nonces ∧ ∀ a a', g ≠ Field.ciphertexts a a' := by
  rw [show at' (tP key) (m + 1) = (tP key).rounds.tail.getD m [] by simp [at']]
  refine Linking.Keep.mem_getD (P := fun F => ∀ g ∈ F, g ≠ Field.nonces ∧ ∀ a a', g ≠ Field.ciphertexts a a') ?_ (by simp)
  simp [Task.rounds]
theorem tP_zero (key : KeyInfo) : at' (tP key) 0 = [.nonces, .octets ((tP key).rounders.sort (· ≤ ·))] := rfl
theorem tP_olds (key : KeyInfo) : (tP key).partyList = (univ : Finset Sit).sort (· ≤ ·) := rfl
theorem tP_news (key : KeyInfo) : (tP key).receiverList = [] := by simp [Task.receiverList, Task.receivers]
theorem tP_first (key : KeyInfo) : First (tP key) (at' (tP key) 0) :=
  ⟨⟨_, tP_zero key, fun g m => by simp at m; subst m; simp [isList]⟩, fun j => by simp [tP_olds]⟩
theorem tP_nocaps (key : KeyInfo) (m : ℕ) : ∀ a a', Field.ciphertexts a a' ∉ at' (tP key) m := by
  intro a a' u
  rcases m with _ | m
  · rw [tP_zero] at u; simp at u
  · exact (tP_late key m _ u).2 a a' rfl
theorem tP_ps_zero (key : KeyInfo) {b ν ct x given i} : (cutP (tP key) (at' (tP key) 0) b ν ct x given i).ps = [] := by
  rw [tP_zero]; simp [cutP, Field.sources, Field.targets, Field.senders]

theorem pk_replies : PkReplies := by
  intro σ o h L w s key B X given ν ct parts f c j n l Q hn hν hl W op last mate step
  obtain ⟨rfl, et, rfl, rfl, w1, w2, w3, w4⟩ := W
  have fe (l' : Link Tri) (a : l'.task = tP key) (b : l'.attempts = 0) : l'.fields = at' (tP key) l'.n := by simp [Link.fields, a, b, at']
  set F := at' (tP key) l.n with hF
  set x := cutP (tP key) F (B l.n) ν ct (X l.n) (given l.n) l.party with hx
  set common := commonP (tP key) F (B l.n) ν (X l.n)
  have cut : l.cut common (privateP (tP key) F (B l.n) ct (given l.n) l.party) = some x :=
    cut_eqP et (fe l et w1) hν fun a a' i m _ => (tP_nocaps key l.n a a' m).elim
  let Post (y : Bytes) (w' : Wires Tri) (s' : σ) : Prop := ∃ said l₂, L.Keeps 0 s s' ∧ Q said (L.core s') ∧ w'.pk = w.pk ∧
    w'.committees = w.committees ∧ w'.links = w.links.set c l₂ ∧ l₂.party = l.party ∧ l₂.first = l.first ∧ l₂.seeds = l.seeds ∧
    l₂.nonce = l.nonce ∧
    ((L.core s).2.runs.length < (L.core s').2.runs.length → l₂.task = (tP key).afterCommit ∧ l₂.n = 17 ∧ l₂.attempts = 0 ∧
      l₂.runBelow = .inr (L.core s).2.runs.length) ∧
    (¬ (L.core s).2.runs.length < (L.core s').2.runs.length → WaitsP (tP key) ν B X h l.parts l.party (l.n + 1) l₂ ∧ l₂.runBelow = l.runBelow) ∧
    (∀ b, said = .sent b → l₂.last = b ∧ l₂.isOpen = !closes l₂) ∧
    (if l.n = 0 then ∀ i ∈ (tP key).partners l.party, L.named s' (l₂.runs i) else l₂.runs = l.runs) ∧
    w'.stored = (if (L.core s).2.stored.length < (L.core s').2.stored.length then
      ((pubs (L.core s')).take 1).map fun y => (l.party, l₂.digest, y.2, l₂.keys) else []) ++ w.stored ∧
    ∀ b, said = .sent b → ∀ name by' to', l₂.fields = [.echo name by' to'] → l₂.party ∈ by' → l₂.party ∉ to' →
      y.length = 32 * to'.length
  suffices Can L.toLow (act kit (.reply c common (privateP (tP key) F (B l.n) ct (given l.n) l.party))) w s Post from
    let ⟨y, w', s', p, said, l₂, q⟩ := this; ⟨y, w', s', said, l₂, p, q⟩
  let w₀ : Wires Tri := { w with links := w.links.set c { l with isOpen := false } }
  have stepped (l₁ : Link Tri) (s₁ : σ) (W : WaitsP (tP key) ν B X h l.parts l.party (l.n + 1) l₁) (e1 : l₁.runBelow = l.runBelow)
      (e2 : l₁.seeds = l.seeds) (e3 : l₁.first = l.first)
      (e6 : if l.n = 0 then Marked L s₁ l₁ else l₁.runs = l.runs) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) :
      Can L.toLow (stepping l.task c x w common ∅ none l₁ 0) w₀ s₁ Post := by
    have r : l₁.common x w 0 common =
        heardP (tP key) F (B l.n) ν (X l.n) (ridOf ν h l.parts) (if l.n = 0 then some f else none) := by
      refine heard_eqP W.2.1 (W.2.2.2.2.2.2.2 (by omega)).1 ?_
      rcases e : l.n with _ | k
      · exact ⟨W.2.2.2.1.trans (by rw [e]), by rw [hF, e]; exact tP_first key, fun i => mate e i⟩
      · exact ⟨by rw [W.2.2.2.1]; omega, fun m => (tP_late key k _ (by rw [hF, e] at m; exact m)).1 rfl⟩
    have hd : (primed x w common l₁ 0).received x = gotAll (tP key) F (given l.n) l.party := by
      have := handed_eqP (l := primed x w common l₁ 0) (F := F) (b := B l.n) (ν := ν) (ct := ct) (x := X l.n) (given := given l.n)
        W.2.1 (tP_k key)
      rwa [show (primed x w common l₁ 0).party = l.party from W.1] at this
    obtain ⟨said, s₂, a, k₂, q⟩ := step (primed x w common l₁ 0) s₁ W e1 e2 cs fun n0 => by rw [if_pos n0] at e6; exact e6
    have no : ¬ ((primed x w common l₁ 0).n = 19 ∧ (primed x w common l₁ 0).attempts = 0 ∧ (primed x w common l₁ 0).task.attempts ≠ 0) := fun u => by
      have : l₁.n = l.n + 1 := W.2.2.2.1
      have : l₁.n = 19 := u.1
      omega
    unfold stepping
    dsimp only
    rw [Road.owing_none _ no (.inr W.2.2.2.2.1)]
    show Can L.toLow (Road.stepped l.task c x ∅ none (primed x w common l₁ 0) (l₁.common x w 0 common)) w₀ s₁ Post
    unfold Road.stepped
    simp only [Road.deposits_none no]
    rw [r, hd, marked]
    obtain ⟨before, b0, b1, b2⟩ := L.look s₁
    obtain ⟨now, n0, n1, n2⟩ := L.look s₂
    refine can_down b0 (can_down a (can_down n0 ?_))
    generalize heardP (tP key) F (B l.n) ν (X l.n) (ridOf ν h l.parts) (if l.n = 0 then some f else none) = r
    have pe : (before.1.length < now.1.length) ↔ (L.core s).2.runs.length < (L.core s₂).2.runs.length := by
      rw [b1, n1, cs]
    have put (w₁ : Wires Tri) (a1 : w₁.pk = w.pk) (a2 : w₁.committees = w.committees) (a3 : w₁.links = w₀.links)
        (a4 : w₁.stored = (if (L.core s).2.stored.length < (L.core s₂).2.stored.length then
          ((pubs (L.core s₂)).take 1).map fun y => (l.party, l₁.digest, y.2, l₁.keys) else []) ++ w.stored) :
        Can L.toLow ((after' l.task (primed x w common l₁ 0) r before.1 now.1).put c said) w₁ s₂ Post := by
      refine can_putP _ _ _ fun y b op' s₃ c₃ k₃ st₃ v vl => ⟨said,
        { after' l.task (primed x w common l₁ 0) r before.1 now.1 with last := b, isOpen := op' },
        (k.trans k₂).trans k₃, c₃ ▸ q, a1, a2, by rw [a3]; exact List.set_set .., ?_, ?_, ?_, ?_, fun hp => ?_, fun hp => ?_,
        fun b' e => ⟨(v b' e).1, (v b' e).2⟩, ?_, ?_, vl⟩
      · simp only [after']; split_ifs <;> exact W.1
      · simp only [after']; split_ifs <;> exact e3
      · simp only [after']; split_ifs <;> exact e2
      · simp only [after']; split_ifs <;> exact W.2.2.2.2.2.2.1.trans w3.symm
      · rw [c₃, ← pe] at hp
        simp only [after', if_pos hp, if_pos (And.intro hp (show l.task.slots ≠ 0 by rw [et]; exact tP_k key))]
        exact ⟨by rw [et], trivial, W.2.2.2.2.1, by rw [b1, cs]⟩
      · rw [c₃, ← pe] at hp
        simp only [after', if_neg hp, if_neg (fun u : _ ∧ _ => hp u.1)]
        exact ⟨W, e1⟩
      · have hr : (after' l.task (primed x w common l₁ 0) r before.1 now.1).runs = l₁.runs := by
          simp only [after']; split_ifs <;> rfl
        split_ifs at e6 ⊢ with n0
        · intro i m
          show L.named s₃ ((after' l.task (primed x w common l₁ 0) r before.1 now.1).runs i)
          rw [hr]; exact k₃.2 _ (k₂.2 _ (e6 i (by rw [W.2.1, W.1]; exact m)).1)
        · show (after' l.task (primed x w common l₁ 0) r before.1 now.1).runs = l.runs
          rw [hr]; exact e6
      · rw [a4, c₃]; congr 2; simp only [after']; split_ifs <;> rfl
    by_cases g : before.2.length < now.2.length
    · rw [if_pos g]
      have len (z : GameState Tri) : (pubs z).length = z.2.stored.length := by simp [pubs]
      rw [b2, n2, len, len, cs] at g
      exact can_modify (put _ rfl rfl rfl (by rw [if_pos g, ← n2, ← W.1]; rfl))
    · rw [if_neg g]
      have len (z : GameState Tri) : (pubs z).length = z.2.stored.length := by simp [pubs]
      rw [b2, n2, len, len, cs] at g
      exact put _ rfl rfl rfl (by rw [if_neg g]; rfl)
  have audit (rid : Bytes) (l₁ : Link Tri) (s₁ : σ) (W : WaitsP (tP key) ν B X h l.parts l.party (l.n + 1) l₁)
      (e1 : l₁.runBelow = l.runBelow) (e2 : l₁.seeds = l.seeds) (e3 : l₁.first = l.first)
      (e6 : if l.n = 0 then Marked L s₁ l₁ else l₁.runs = l.runs) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) :
      Can L.toLow (auditing l.task c x w common ∅ none rid l₁) w₀ s₁ Post := by
    unfold auditing
    split_ifs with hc
    · have n2 : l.n ≠ 0 := by have := W.2.2.2.1; omega
      refine can_calm0 (calm_sec (.ask (.g ..)) rfl) fun a s₂ c₂ k₂ v => ?_
      rw [v rfl]
      exact stepped l₁ s₂ W e1 e2 e3 (by rw [if_neg n2] at e6 ⊢; exact e6) (k.trans k₂) (c₂.trans cs)
    · exact stepped l₁ s₁ W e1 e2 e3 e6 k cs
  have test (s₁ : σ) (k : L.Keeps 0 s s₁) (cs : L.core s₁ = L.core s) : Can L.toLow (Road.testing kit c x w common l) w₀ s₁ Post := by
    unfold Road.testing
    refine can_calm0 (calm_spoiledP l) fun bad s₂ c₂ k₂ e => ?_
    subst e
    by_cases n0 : l.n = 0
    · have fst : First (tP key) F := by rw [hF, n0]; exact tP_first key
      have by' (i) : x.bytes i = ν i := by simp only [hx, Cut.bytes, listed_firstP fst l.party i, Option.elim]
      rw [if_pos n0, funext by', et, tP_olds, tP_news, List.append_nil]
      refine can_calm0 (calm_hash _ _) fun rid s₃ c₃ k₃ e => ?_
      subst e
      rw [Road.viewing_none (h := .inr w1)]
      unfold Road.sealing
      refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ k₄ e => ?_
      dsimp only
      rw [if_pos (by omega)]
      have ps0 : x.ps = [] := by rw [hx, show F = at' (tP key) 0 by rw [hF, n0]]; exact tP_ps_zero key
      refine can_calm2 (calm_keyed2 (by rw [et]; rfl) fun y m => by rw [ps0] at m; exact absurd m (List.not_mem_nil)) ?_
      rintro _ s₅ c₅ k₅ ⟨keys, runs, rfl, v⟩
      refine audit _ _ s₅ ?_ rfl rfl rfl (by rw [if_pos n0]; exact v)
        ((((k.trans k₂).trans k₃).trans k₄).trans k₅) (c₅.trans (c₄.trans (c₃.trans (c₂.trans cs))))
      refine ⟨rfl, et, rfl, rfl, w1, w2, w3, fun _ => ⟨rfl, ?_, rfl⟩⟩
      show dg = _
      rw [e, viewed, if_pos n0, dgP, show dgP (tP key) ν B X h l.parts l.n = ridOf ν h l.parts by rw [n0]; rfl]; rfl
    · rw [if_neg n0]
      obtain ⟨a1, a2, a3⟩ := w4 (by omega)
      show Can L.toLow (viewing kit c x w common ∅ l l.sid) w₀ s₂ Post
      rw [Road.viewing_none (h := .inr w1)]
      unfold Road.sealing
      refine can_calm0 (calm_hash _ _) fun dg s₄ c₄ k₄ e => ?_
      dsimp only
      rw [if_neg (by omega)]
      refine audit _ _ s₄ ?_ rfl rfl rfl (by rw [if_neg n0])
        ((k.trans k₂).trans k₄) (c₄.trans (c₂.trans cs))
      refine ⟨rfl, et, rfl, rfl, w1, w2, w3, fun _ => ⟨a1, ?_, a3⟩⟩
      show dg = _
      rw [e, viewed, if_neg n0, dgP, ← hF, a2]
  refine can_get ?_
  rw [hl]
  dsimp only
  rw [reply_eq]
  refine can_get (can_need op (can_modify ?_))
  rw [cut]
  dsimp only [Option.elim]
  rcases e : x.listed l.party with _ | y
  · exact test s keeps_refl rfl
  have own : R5.Walk.Calm L.toLow 0 (l.entry l.last y.1) fun v _ => v = y.2 := by
    rw [hx, listed_eqP] at e
    obtain ⟨g, m, rfl⟩ := Option.map_eq_some_iff.1 e
    have m := List.find?_some m
    have m := (of_decide_eq_true m).1
    cases g <;> simp [isList] at m <;> exact calm_pure fun _ => by simp [R5.Walk.bytesAt, w3, last, et]
  exact can_calm0 own fun v s₁ c₁ k₁ e => can_need e.symm (test s₁ k₁ c₁)
end MoulinHelped.ByteMove.PkWit.Pass
