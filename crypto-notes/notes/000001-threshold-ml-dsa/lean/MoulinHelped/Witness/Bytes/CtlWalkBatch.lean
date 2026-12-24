import MoulinHelped.Witness.Bytes.CtlAtLem
import MoulinHelped.Witness.Bytes.CtlGateBatch
import MoulinHelped.Witness.Bytes.CtlGateTab
import MoulinHelped.Witness.Bytes.PartAlone
import MoulinHelped.Witness.Bytes.RunKeyLateSeat
import MoulinHelped.Witness.OnBytes.RunIdealStart
open Common.Hop MoulinHelped.Approvals MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora)
open MoulinHelped.ByteMove.Run (kit)

section frame
variable {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {γ : Type}
def CwGoes (Lv : ℕ) (g : (z : (whole kit Lv).Z) → (whole kit Lv).V z) (l₀ : Seen (flagOr kit Lv).V) (σ : (whole kit Lv).σ)
    (P : Bool → Prog (Call KG) Reply γ) (Q : (Bool → γ) → Hosts KG → (game kit Lv).σ → Prop) : Prop :=
  ∃ (df : Hosts KG) (zf : (game kit Lv).σ) (l'' : Seen (flagOr kit Lv).V) (a : Bool → γ), Tabled g l₀ l'' ∧ Q a df zf ∧
    ∀ rule, Goes (whole kit Lv) g σ (P rule) (a rule) ((df, zf), l'')
theorem cw_step {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) {x : Call KG} {d d' : Hosts KG}
    {z z' : (game kit Lv).σ} {r : Reply x} (w : Walk kit Lv g (Approvals.answer kit x d) z (r, d') z')
    {f : Bool → Reply x → Prog (Call KG) Reply γ} {Q : (Bool → γ) → Hosts KG → (game kit Lv).σ → Prop}
    (hc : ∀ l', Tabled g l₀ l' → CwGoes Lv g l₀ ((d', z'), l') (fun rule => f rule r) Q) :
    CwGoes Lv g l₀ ((d, z), l) (fun rule => .ask x (f rule)) Q := by
  obtain ⟨l', st, t'⟩ := wk_walk kit w l
  obtain ⟨df, zf, l'', a, t'', q, h⟩ := hc l' (tabled_trans t t')
  exact ⟨df, zf, l'', a, t'', q, fun rule => goes_ask st (h rule)⟩
theorem cw_stepG {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) {x : Call KG} {d d' : Hosts KG}
    {z z' : (game kit Lv).σ} {r : Reply x} (w : Walk kit Lv g (Approvals.answer kit x d) z (r, d') z')
    {f : Bool → Reply x → Prog (Call KG) Reply γ} {Q : (Bool → γ) → Hosts KG → (game kit Lv).σ → Prop}
    (hc : ∀ (l' : Seen (flagOr kit Lv).V) (r'' : Reply x) (d'' : Hosts KG) (z'' : (game kit Lv).σ),
      r'' = r → d'' = d' → z'' = z' → Tabled g l₀ l' → CwGoes Lv g l₀ ((d'', z''), l') (fun rule => f rule r'') Q) :
    CwGoes Lv g l₀ ((d, z), l) (fun rule => .ask x (f rule)) Q :=
  cw_step t w fun l' t' => hc l' r d' z' rfl rfl rfl t'
theorem cw_ret {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) (d : Hosts KG) (z : (game kit Lv).σ) (b : Bool → γ)
    {Q : (Bool → γ) → Hosts KG → (game kit Lv).σ → Prop} (q : Q b d z) : CwGoes Lv g l₀ ((d, z), l) (fun rule => .ret (b rule)) Q :=
  ⟨d, z, l, b, t, q, fun _ => goes_ret _ _⟩
theorem cw_eq {l₀ : Seen (flagOr kit Lv).V} {σ : (whole kit Lv).σ} {P P' : Bool → Prog (Call KG) Reply γ}
    {Q : (Bool → γ) → Hosts KG → (game kit Lv).σ → Prop} (e : ∀ rule, P rule = P' rule) (h : CwGoes Lv g l₀ σ P' Q) : CwGoes Lv g l₀ σ P Q := by
  rw [show P = P' from funext e]; exact h
end frame

section steps
variable {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {γ β : Type} {l₀ : Seen (flagOr kit Lv).V}
  {σ : (whole kit Lv).σ} {Q : (Bool → γ) → Hosts KG → (game kit Lv).σ → Prop}
theorem cw_q {F : Bool → CoordinatorProg KG β → Log KG → Prog (Call KG) Reply γ} {q : Bool → Question KG}
    {f : Bool → ByteBlame.CorruptReply KG → CoordinatorProg KG β} {s : Bool → Log KG}
    (h : CwGoes Lv g l₀ σ (fun rule => F rule (.ask (.inr (some (q rule))) (f rule)) (s rule)) Q) :
    CwGoes Lv g l₀ σ (fun rule => upToC kit rule (F rule) (.ask (.inr (some (q rule))) (f rule)) (s rule)) Q := h
theorem cw_word {w : OperatorCall KG} {k : Bool → Reply (.inl w) → Prog (Play KG) Play.Reply γ} {H : Bool → CoordinatorProg KG (β × List ℕ)}
    {s : Bool → Log KG} {Q : (Bool → γ × Option β × Bool) → Hosts KG → (game kit Lv).σ → Prop}
    (h : CwGoes Lv g l₀ σ (fun rule => .ask (.inl w) fun y => meetC kit rule true (k rule y) (H rule) ((s rule).after kit (.inl w) y)) Q) :
    CwGoes Lv g l₀ σ (fun rule => meetC kit rule true (.ask (.inl (.inl w)) (k rule)) (H rule) (s rule)) Q := h
theorem cw_act {a' : Bool → ByteBlame.CorruptReply KG} {k : Bool → Option (Question KG) → Prog (Play KG) Play.Reply γ} {q : Bool → Question KG}
    {f : Bool → ByteBlame.CorruptReply KG → CoordinatorProg KG (β × List ℕ)} {s : Bool → Log KG} {Q : (Bool → γ × Option β × Bool) → Hosts KG → (game kit Lv).σ → Prop}
    (h : CwGoes Lv g l₀ σ (fun rule => upToC kit rule (fun h s => meetC kit rule true (k rule (asked h)) h s)
      (f rule { a' rule with mute := (a' rule).mute ∪ (s rule).cut }) { s rule with cut := ∅ }) Q) :
    CwGoes Lv g l₀ σ (fun rule => meetC kit rule true (.ask (.inr (a' rule)) (k rule)) (.ask (.inr (some (q rule))) (f rule)) (s rule)) Q := h
theorem cw_ite_p {α δ : Type} {c : Bool → Prop} [∀ rule, Decidable (c rule)] {A B : Bool → ByteBlame.Coordinator KG δ} {m : Bool → ByteBlame.CoordRuns KG}
    {gg : Bool → δ × ByteBlame.CoordRuns KG → Prog (ByteMove KG ⊕ Option (Question KG)) (Two ByteMove.Reply (Asks KG)) α}
    {F : Bool → CoordinatorProg KG β → Log KG → Prog (Call KG) Reply γ} {M : Bool → α → β} {s : Bool → Log KG}
    (hc : ∀ rule, ¬ c rule) (k' : CwGoes Lv g l₀ σ (fun rule => upToC kit rule (F rule) (M rule <$> (B rule (m rule)).bind (gg rule)) (s rule)) Q) :
    CwGoes Lv g l₀ σ (fun rule => upToC kit rule (F rule) (M rule <$> ((if c rule then A rule else B rule) (m rule)).bind (gg rule)) (s rule)) Q := by
  refine cw_eq (fun rule => ?_) k'
  rw [if_neg (hc rule)]
theorem cw_ite_t {α δ : Type} {c : Bool → Prop} [∀ rule, Decidable (c rule)] {A B : Bool → ByteBlame.Coordinator KG δ} {m : Bool → ByteBlame.CoordRuns KG}
    {gg : Bool → δ × ByteBlame.CoordRuns KG → Prog (ByteMove KG ⊕ Option (Question KG)) (Two ByteMove.Reply (Asks KG)) α}
    {F : Bool → CoordinatorProg KG β → Log KG → Prog (Call KG) Reply γ} {M : Bool → α → β} {s : Bool → Log KG}
    (hc : ∀ rule, c rule) (k' : CwGoes Lv g l₀ σ (fun rule => upToC kit rule (F rule) (M rule <$> (A rule (m rule)).bind (gg rule)) (s rule)) Q) :
    CwGoes Lv g l₀ σ (fun rule => upToC kit rule (F rule) (M rule <$> ((if c rule then A rule else B rule) (m rule)).bind (gg rule)) (s rule)) Q := by
  refine cw_eq (fun rule => ?_) k'
  rw [if_pos (hc rule)]
theorem cw_two (rule refuse : Bool) (a₀ a₁ : ByteBlame.CorruptReply KG) (k : Option (Question KG) → Prog (Play KG) Play.Reply Aim)
    (s : Log KG) : meetC kit rule refuse (.ask (.inr a₀) fun _ => .ask (.inr a₁) k) (coordinator 1) s =
      upToC kit rule (fun h s => meetC kit rule refuse (k (asked h)) h s)
        (caHubMap <$> ((caLife (caUp a₀ s) (caK (caUp a₀ s)) 0 {} (caUp a₁ { s with cut := ∅ }) >>= fun r =>
          pure ((caUp a₀ s).key, r)) ([], ∅))) { { s with cut := ∅ } with cut := ∅ } := by
  rw [ca_hub]
  simp only [ca_life]
  rfl
end steps

def cwAct (key : KeyInfo) (roster name : Bytes) (M : Finset (Party KG)) : ByteBlame.CorruptReply KG :=
  ⟨fun _ => [], M, key, roster, name, 0, none, false, textSearch, ∅, false, 0⟩
theorem cw_chosen (key : KeyInfo) (r n : Bytes) (M : Finset (Party KG)) :
    chosenSigners (G := KG) key.committee [caS0, caS1, caS2] (cwAct key r n M).signers = ({1, 2, 3} : Finset ℕ) := by
  unfold chosenSigners
  rw [if_neg fun h => by
    have h2 := h.2
    rw [show (cwAct key r n M).signers = ∅ from rfl, Finset.card_empty] at h2
    exact absurd h2 (show (0 : ℕ) ≠ 3 by decide)]
  change Finset.image KG.point (List.take 3 [caS0, caS1, caS2]).toFinset = {1, 2, 3}
  decide
def cwK (key : KeyInfo) (roster name : Bytes) : Prog (Play KG) Play.Reply Aim :=
  .ask (.inr (cwAct key roster name ∅)) fun _ => .ask (.inr (cwAct key roster name ∅)) fun _ =>
    .ask (.inl (.inl (.restart caS0))) fun _ => .ask (.inl (.inl (.restart caS1))) fun _ =>
      .ask (.inl (.inl (.restart caS2))) fun _ => .ask (.inr (cwAct key roster name ∅)) fun _ =>
        .ask (.inr (cwAct key roster name ∅)) fun _ => .ret far
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT)
structure CwAt (Lv : ℕ) (g : (z : (whole kit Lv).Z) → (whole kit Lv).V z) (tab : ByteMove.Wit.Tab kit) (h : Bytes → Dig)
    (pk : ByteMove.Run.Sit → Bytes) (S : Script) (Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h) (ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes)
    (d : Hosts KG) (w : Wires KG) (m : ByteMove.Run.Below) : Prop where
  sd : Sound tab Lo
  ky : ByteMove.Run.Keys pk
  home : S.key.committee = 0
  table : ∀ v, (g (.inr v) : (game kit Lv).V v) = tab v
  round : Round S ct tab Lo pk 31 ∅ w m
  lay : KlLay S h pk 31 ∅ d
  rt : ∀ e ∈ d.disk, e.2.rho = S.key.rho ∧ e.2.t = S.key.t
  tl : d.traces.length = 3

open MoulinHelped.ByteMove.Run.OnBytes (Script gbParts) in
def CwSt {Lv : ℕ} (tab : ByteMove.Wit.Tab kit) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script)
    (Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h) (d : Hosts KG) (w : Wires KG) (m : ByteMove.Run.Below)
    (d' : Hosts KG) (z' : (game kit Lv).σ) : Prop :=
  d'.disk = d.disk ∧ d'.committees = d.committees ∧ d'.spent = d.spent ∧
  ∃ (w₁ w₂ w₃ : Wires KG) (m₁ m₂ m₃ : ByteMove.Run.Below) (y₀ y₁ y₂ : Bytes), z' = ((w₃, m₃.1), m₃.2) ∧
    ByteMove.Wit.Answers kit tab ((w, m.1), m.2) (.start caS0 (encode (gbParts S h pk))) (some y₀) ((w₁, m₁.1), m₁.2) ∧
    ByteMove.Wit.Answers kit tab ((w₁, m₁.1), m₁.2) (.start caS1 (encode (gbParts S h pk))) (some y₁) ((w₂, m₂.1), m₂.2) ∧
    ByteMove.Wit.Answers kit tab ((w₂, m₂.1), m₂.2) (.start caS2 (encode (gbParts S h pk))) (some y₂) ((w₃, m₃.1), m₃.2) ∧
    (Lo.core m₃).2 = (Lo.core m).2 ∧ w₃.stored = w.stored
theorem cw_act_key (key : KeyInfo) (r n : Bytes) (M : Finset (Party KG)) : (cwAct key r n M).key = key := rfl
theorem cw_act_roster (key : KeyInfo) (r n : Bytes) (M : Finset (Party KG)) : (cwAct key r n M).committee = r := rfl
theorem cw_act_name (key : KeyInfo) (r n : Bytes) (M : Finset (Party KG)) : (cwAct key r n M).name = n := rfl
theorem cw_act_mute (key : KeyInfo) (r n : Bytes) (M : Finset (Party KG)) : (cwAct key r n M).mute = M := rfl

theorem cw_up_key (a : ByteBlame.CorruptReply KG) (s : Log KG) : (caUp a s).key = a.key := rfl
theorem cw_up_roster (a : ByteBlame.CorruptReply KG) (s : Log KG) : (caUp a s).committee = a.committee := rfl
theorem cw_up_name (a : ByteBlame.CorruptReply KG) (s : Log KG) : (caUp a s).name = a.name := rfl

open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
abbrev cwParts (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) (S : Script) (X : Bytes) : List Bytes :=
  [text "moulin-h-1", le 1 2, le 1 4, yOf h pk, counted (List.map (Setup.point KG) [caS0, caS1, caS2]), gbName S h pk, counted [1, 2, 3], X]
open MoulinHelped.ByteMove.Run.OnBytes (Script yOf gbName) in
theorem cw_len_name (S : Script) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) : (gbName S h pk).length = 64 := by
  show (ByteMove.Run.dgOf _ _ _ h _ 31).length = 64
  rw [ByteMove.Run.dgOf]
  simp [hashOf]
open MoulinHelped.ByteMove.Run.OnBytes (Script yOf gbName) in
theorem cw_len_roster (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) : (yOf h pk).length = 64 := by
  simp [yOf, hashOf]
theorem cw_len_key (o : Oracles) (h : Bytes → Dig) (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : (Approvals.keyOf o h rho T).length = 64 := by
  simp [Approvals.keyOf, hashOf]
open MoulinHelped.ByteMove.Run.OnBytes (Script yOf gbName) in
theorem cw_decode (S : Script) (h : Bytes → Dig) (pk : ByteMove.Run.Sit → Bytes) :
    decodeParts (encode (cwParts h pk S (Approvals.keyOf S.g h S.key.rho S.key.t))) =
      some (cwParts h pk S (Approvals.keyOf S.g h S.key.rho S.key.t)) := by
  refine ByteMove.Run.Ideal.decode_short (by simp) ?_
  simp only [cwParts, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    cw_len_name, cw_len_roster, cw_len_key, le_refl]
  decide
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
theorem cw_read {S : Script} {h : Bytes → Dig} {pk : ByteMove.Run.Sit → Bytes} {d : Hosts KG} (ly : KlLay S h pk 31 ∅ d)
    (j : Party KG) : ∃ r, d.read kit (kit.host j) (yOf h pk) = some (j, r) ∧ (j, r) ∈ d.disk := by
  obtain ⟨r, hr⟩ := ly.stored j (by simp [ByteMove.Run.lvl])
  unfold Hosts.read
  have hs : (d.disk.find? fun e => decide (kit.host e.1 = kit.host j ∧ e.2.committee = yOf h pk)).isSome :=
    List.find?_isSome.2 ⟨(j, r), hr, decide_eq_true ⟨rfl, (ly.disk _ hr).2.1⟩⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
  have pe : kit.host e.1 = kit.host j ∧ e.2.committee = yOf h pk := by simpa using List.find?_some he
  have me := List.mem_of_find?_eq_some he
  obtain ⟨e1, e2⟩ := e
  have : e1 = j := pe.1
  subst this
  exact ⟨e2, he, me⟩

open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT) in
theorem cww_start {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {pk : ByteMove.Run.Sit → Bytes} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    {ct : ByteMove.Run.Sit → ByteMove.Run.Sit → Bytes} {d : Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (A : CwAt Lv g tab h pk S Lo ct d w m) (j : Party KG) (X : Bytes) (hX : X = Approvals.keyOf S.g h S.key.rho S.key.t)
    {zj zj' : (game kit Lv).σ} {y : Option Bytes}
    (st : BStep kit Lv g (.start j (encode (gbParts S h pk))) zj y zj') :
    ∃ r, (j, r) ∈ d.disk ∧ ∀ dj : Hosts KG, dj.disk = d.disk → Walk kit Lv g (Approvals.answer kit (.inr (.start j (encode (cwParts h pk S X)))) dj) zj
      (y, ggStart dj j (cwParts h pk S X) r (yOf h pk)
        [ggKey r (g (.inr (.inr (.inl (.hash (ggImage r (g (.inr (.inl (.inr (.inr (.a r.rho)))))))))))), ggImage r (g (.inr (.inl (.inr (.inr (.a r.rho))))))] y) zj' := by
  subst hX
  obtain ⟨r, hr, mr⟩ := cw_read A.lay j
  obtain ⟨-, e1, e2, -⟩ := A.lay.disk _ mr
  have hrt := A.rt _ mr
  refine ⟨r, mr, fun dj hdj => ?_⟩
  have hr' : dj.read kit (kit.host j) (yOf h pk) = some (j, r) := by
    unfold Hosts.read at *; rw [hdj]; exact hr
  exact gw_start kit g j _ _ _ _ _ _ _ _ dj r (cw_decode S h pk) hr' e1 e2 (gb_keyAt A.sd m g A.table r hrt.1 hrt.2).symm st

theorem cw_fits (key : KeyInfo) (p : List Bytes) (W : Party KG → Bytes) (hW : ∀ j, (W j).length = (caFirst j).length) (j : Party KG) :
    (ByteBlame.parts (paL key p) j (W j)).isSome := by
  unfold ByteBlame.parts
  rw [Option.isSome_map, pa_forms]
  apply pa_cut
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · split_ifs at hx
      · exact (List.eq_of_mem_replicate hx) ▸ rfl
      · simp at hx
  · rw [hW]
    simp only [caFirst, List.length_replicate]
    split_ifs <;> simp
theorem cw_blamed (l : Link KG) (j : Party KG) (b : Bytes) (hb : 64 ≤ b.length) : complainedOf l j b = none := by
  unfold complainedOf
  rw [List.find?_eq_none]
  intro i _
  have h1 : (le 1 (l.task.number i)).length = 1 := by simp [le]
  simp only [decide_eq_true_eq]
  intro e
  rw [e, h1] at hb
  omega
theorem cw_first (key : KeyInfo) (p : List Bytes) (W : Party KG → Bytes) (hW : ∀ j, (W j).length = (caFirst j).length) :
    ¬ (ByteBlame.sortMessages (paL key p) (fun j => some (W j)) fun j d => (ByteBlame.parts (paL key p) j d).isSome).Nonempty := by
  have h64 (j : Party KG) : 64 ≤ (W j).length := by rw [hW]; simp only [caFirst, List.length_replicate]; split_ifs <;> omega
  simp only [Finding.Nonempty, ByteBlame.sortMessages]
  simp
  exact ⟨fun a _ _ => Option.isSome_iff_ne_none.1 (cw_fits key p W hW a), fun a _ => cw_blamed _ a _ (h64 a)⟩

open MoulinHelped.ByteMove.Run.OnBytes (Script gbT) in
theorem cw_len_first (S : Script) (j : Party KG) (y : Bytes) {α : Type} (seeds : List α)
    (hy : y.length = 64 + (if j ∈ (gbT S).rounders then 192 * seeds.length else 0))
    (hs : seeds.length = (if j ∈ (gbT S).rounders then 2 * (gbT S).attempts else 0)) : y.length = (caFirst j).length := by
  have hg : gbT S = paT S.key := by simp only [gbT, paT, pa_univ]
  have hm : j ∈ (gbT S).rounders ↔ j.val < 3 := by rw [hg, ← Finset.mem_sort (· ≤ ·)]; exact pa_mem_r S.key j
  have ht : (gbT S).attempts = 4 := rfl
  rw [hy, hs, ht]
  simp only [caFirst, List.length_replicate]
  by_cases h2 : j.val < 3
  · rw [if_pos (hm.2 h2), if_pos (hm.2 h2), if_pos (by omega)]
  · rw [if_neg (fun e => h2 (hm.1 e)), if_neg (by omega)]

theorem cw_first'' (key : KeyInfo) (p : List Bytes) (said : Party KG → Bytes) (y₀ y₁ y₂ : Bytes)
    (hW : ∀ j, (caTrip y₀ y₁ y₂ j).length = (caFirst j).length) (C : Finset (Party KG)) (hC : C = ∅) :
    ¬ (ByteBlame.sortMessages (paL key p) (fun j => if j ∈ C then none else if j ∈ (∅ : Finset (Party KG)) then some (said j)
      else caTrip (some y₀) (some y₁) (some y₂) j) fun j d => (ByteBlame.parts (paL key p) j d).isSome = true).Nonempty := by
  subst hC
  have hw : (fun j : Party KG => if j ∈ (∅ : Finset (Party KG)) then none else if j ∈ (∅ : Finset (Party KG)) then some (said j)
      else caTrip (some y₀) (some y₁) (some y₂) j) = fun j => some (caTrip y₀ y₁ y₂ j) := by
    funext j
    simp only [Finset.notMem_empty, if_false]
    unfold caTrip
    split_ifs <;> rfl
  rw [hw]
  exact cw_first key p _ hW
theorem cw_dead (d : Hosts KG) (tl : d.traces.length = 3) (P0 P1 P2 : List Bytes) (r0 r1 r2 : Report) (ro : Bytes)
    (x0 x1 x2 : List Bytes) (y0 y1 y2 : Bytes) (c : ℕ) (hc : 3 ≤ c ∧ c < 6) :
    ∃ τ, (ggRestarted kit caS2 (ggRestarted kit caS1 (ggRestarted kit caS0 (ggStart (ggStart (ggStart d caS0 P0 r0 ro x0 (some y0))
      caS1 P1 r1 ro x1 (some y1)) caS2 P2 r2 ro x2 (some y2))))).traces[c]? = some τ ∧ τ.live = false := by
  obtain ⟨h1, h2⟩ := hc
  interval_cases c <;> simp [ggRestarted, ggStart, List.getElem?_append_right, tl, kit, caS0, caS1, caS2]
theorem cww_dead {Lv : ℕ} (g : (z : (whole kit Lv).Z) → (whole kit Lv).V z) (c : ℕ) (a b : Bytes) (d : Hosts KG)
    (h : ∃ τ, d.traces[c]? = some τ ∧ τ.live = false) (z : (game kit Lv).σ) :
    Walk kit Lv g (Approvals.answer kit (.inr (.reply c a b)) d) z (none, d) z := by
  obtain ⟨τ, hc, hl⟩ := h
  exact gw_dead kit g c a b d τ hc hl z
end MoulinHelped.OnBytes.Witness
