import MoulinHelped.Witness.Bytes.RunTableWide
import MoulinHelped.Witness.OnBytes.MachSFirst
import MoulinHelped.Witness.OnBytes.MachSLen
import MoulinHelped.Witness.OnBytes.MachStep
import MoulinHelped.Witness.OnBytes.MachTable
open Common.Hop Moulin MoulinMajority MoulinHelped.OnBytes
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness MoulinHelped.ByteMove.Wit
open MoulinHelped.Approvals (Does hashOf)
open MoulinHelped.OnBytes.Witness (tbStream tb_draw tb_not_spent tbWide tw_wide tw_not_spent tb_zero_draw spent_zero)

def tmSide (h : Bool) (a : Fin (2 ^ 21) → Twin) : Stream :=
  if h then 0 else tbStream fun k => if hk : k < 2 ^ 21 then (a ⟨k, hk⟩).1.val else 0

theorem tm_side_lt (a : Fin (2 ^ 21) → Twin) (k : ℕ) : (if hk : k < 2 ^ 21 then (a ⟨k, hk⟩).1.val else 0) < Moulin.P := by
  split
  · exact ZMod.val_lt _
  · norm_num [Moulin.P]

theorem tm_side_draw (h : Bool) (a : Fin (2 ^ 21) → Twin) (ha : ∀ k, (a k).2 = 0) (k : Fin (2 ^ 21)) :
    (tmSide h a).draw (modulus h) k = side h (a k) := by
  cases h
  · show (tbStream _).draw Moulin.P k = (a k).1.val
    rw [tb_draw _ (tm_side_lt a) k k.2, dif_pos k.2]
  · show Stream.draw (fun _ => 0) q k = (a k).2.val
    rw [tb_zero_draw q k (by norm_num [q]), ha k, ZMod.val_zero]

theorem tm_side_tame (h : Bool) (a : Fin (2 ^ 21) → Twin) : ¬ Spent (tmSide h a) := by
  cases h
  · exact tb_not_spent _ (tm_side_lt a)
  · exact spent_zero

def tmStreams (T : Table Tri) : Streams where
  gs w y := if w = label "source" then 0 else if w = label "draw" then tbWide
    else pick (Hit w y) fun x => tmSide x.2.2.2 (T x.1 x.2.1 x.2.2.1)
  prf w y := if w = label "pad" then pick (padEnd · <:+ y) fun x => tmSide x.2.2 (T x.1 x.2.1 .online) else 0
  audit y := by
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
    exact pick_none _ fun x ⟨p, hp, hw, _⟩ => (input_labels hp).1 hw
  echo y := if_neg (by decide +kernel)

theorem tm_gs_def (T : Table Tri) (w y : Bytes) : (tmStreams T).gs w y = if w = label "source" then 0
    else if w = label "draw" then tbWide else pick (Hit w y) fun x => tmSide x.2.2.2 (T x.1 x.2.1 x.2.2.1) := rfl
theorem tm_prf_def (T : Table Tri) (w y : Bytes) : (tmStreams T).prf w y =
    if w = label "pad" then pick (padEnd · <:+ y) (fun x => tmSide x.2.2 (T x.1 x.2.1 .online)) else 0 := rfl

theorem tm_serve (T : Table Tri) (hq : ∀ i j u k, (T i j u k).2 = 0) (wd : Sit → Vals) (hw : ∀ j, wd j = 0) :
    (tmStreams T).Serve T wd := by
  refine ⟨fun i j rid h k _ => ?_, fun i j u h name y k hy => ?_, fun j => ⟨0, fun a b => ?_⟩⟩
  · have e : padEnd (i, j, h) <:+ encode [rid, le 1 (Tri.point i), le 1 (Tri.point j), le 8 (modulus h)] := encode_end _ _
    rw [tm_prf_def, if_pos rfl, pick_eq _ (padEnd_one _) e]
    exact tm_side_draw h _ (fun k => hq i j .online k) k
  · have e : Hit (label y.1) (encode (name :: y.2)) (i, j, u, h) := ⟨y, hy, rfl, encode_end _ _⟩
    rw [tm_gs_def, if_neg (input_labels hy).2.1, if_neg (input_labels hy).2.2, pick_eq _ (hit_one _ _) e]
    exact tm_side_draw h _ (fun k => hq i j u k) k
  · have e : ∀ c : Fin 4, (tmStreams T).gs (label "draw") (encode [((tmStreams T).gs (label "source")
        (encode [List.ofFn (0 : Fin 64 → Fin 256), a, b])).read 0 64, text "wide", le 2 c]) = tbWide := fun c => by
      rw [tm_gs_def, if_neg (by decide +kernel), if_pos rfl]
    rw [funext e, tw_wide, hw j]

theorem tm_pick_tame {X : Type} (P : X → Prop) (f : X → Stream) (hf : ∀ x, ¬ Spent (f x)) : ¬ Spent (pick P f) := by
  unfold pick
  split
  · exact hf _
  · exact spent_zero

theorem tm_tame (T : Table Tri) : (∀ w y, ¬ Spent ((tmStreams T).gs w y)) ∧ (∀ w y, ¬ Spent ((tmStreams T).prf w y)) ∧
    ∀ y, (tmStreams T).prf (label "pair") y = 0 := by
  refine ⟨fun w y => ?_, fun w y => ?_, fun y => by rw [tm_prf_def, if_neg (by decide +kernel)]⟩
  · rw [tm_gs_def]
    split_ifs
    · exact spent_zero
    · exact tw_not_spent
    · exact tm_pick_tame _ _ fun x => tm_side_tame _ _
  · rw [tm_prf_def]
    split_ifs
    · exact tm_pick_tame _ _ fun x => tm_side_tame _ _
    · exact spent_zero

def MachineTame : Prop := kit.Ok ∧ ∀ (g : Oracles) (T : Table Tri) (rid : Dig) (wd : Sit → Vals), Plain T →
  (∀ j, wd j ∈ (fixed g drawWideMask).support) → (∀ i j u k, (T i j u k).2 = 0) → (∀ j, wd j = 0) →
  ∃ (S : Streams), (∀ w y, ¬ Spent (S.gs w y)) ∧ (∀ w y, ¬ Spent (S.prf w y)) ∧ (∀ y, S.prf (label "pair") y = 0) ∧
  let tab := machTab S g (machH rid); let h := machH rid; let L := machLow S g (machH rid)
  Wit.Fair kit tab ∧ (∀ parts, hashOf h "rid" parts = List.ofFn rid) ∧
    (∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (Wit.handler kit q m))).support) ∧ (∀ m, L.core m = m.1.2) ∧
    (∃ pk m, (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support ∧ Keys pk ∧ L.core m = .init ∧ 6 ≤ L.room m) ∧
    (∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → (l.task = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ l.task = .batch univ key 4) → (l.n = 2 → l.seeds = []) →
      l.sid.length = 64 → (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T l.party else fun _ => none } 0
        (if l.n = 23 ∧ l.task matches .keygen _ then wd l.party else 0)).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
    (∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
    ∀ (l : Link Tri) m e keys d z, l.runBelow = .inl e → Does g (.abort e) (L.core m) (.disclosed keys d) z → (∀ x ∈ l.seeds, L.named m x) →
      (∀ i ∈ l.task.partners l.party, L.named m (l.runs i)) →
      ∃ y m', L.act (.abort l) m (some y) m' ∧ y.length = 64 * (l.seeds.length + (l.task.partners l.party).length)

theorem machine_tame : MachineTame := by
  refine ⟨kit_ok', fun g T rid wd hP hw hq hw0 => ?_⟩
  let S := tmStreams T
  have hS : S.Serve T wd := tm_serve T hq wd hw0
  obtain ⟨t1, t2, t3⟩ := tm_tame T
  refine ⟨S, t1, t2, t3, mach_fair S g _, mach_hash_rid rid, fun q m r m' h => h, fun m => rfl, ?_,
    machv_step_inl S g _ T wd hP hS, ?_, ?_⟩
  · obtain ⟨pk, m, hmem, hk, hcore, -, hring⟩ := machs_first (machTab S g (machH rid))
    refine ⟨pk, m, hmem, hk, hcore, ?_⟩
    show 6 ≤ kit.m - m.2.2.2.length
    rw [hring]
    simp [kit]
  · intro l r p m e y z he hs hd
    exact ⟨(((), z), m.2), machs_next (machTab S g (machH rid)) g (machv_oraTab S g _) l e he hs r p m.1.2 m.2 y z hd, rfl,
      le_refl _, le_rfl⟩
  · intro l m e keys d z he hd hs hr
    exact ⟨_, _, machs_stop (machTab S g (machH rid)) g (machv_oraTab S g _) l e he m.1.2 m.2 keys d z hd,
      machs_stop_len m.2 l hs hr⟩

end MoulinHelped.ByteMove.Run
