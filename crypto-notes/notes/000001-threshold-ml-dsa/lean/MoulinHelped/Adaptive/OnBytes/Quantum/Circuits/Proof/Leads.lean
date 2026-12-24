import MoulinHelped.Adaptive.OnBytes.Quantum.Circuits.Statement
import MoulinHelped.Adaptive.OnBytes.Proof.ByteReduced
import MoulinHelped.Proof.RealXSteps
/-! # The routine and the counts of the layers above the game over ideal channels -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Circuits
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Byte (wspends_bind)
open MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Count
open MoulinHelped.ByteMove (calls_right_all spends_serve_all calls_via_side)
open Common (Layer Nothing onBelow)
variable {G : Setup} {β : Type} (k : Kit G)

def ansW (_ : Unit) : (x : ByteMove G) → Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) x.Reply
  | .ora z => .ask (.inl (.ora z)) .ret
  | .fn f => (callFun f).via fun y => .ask (.inl y) .ret
  | x => Prod.fst <$> (wire k Win).host x { pk := fun _ => [] }
theorem reads_wire : (wire k Win).Reads ByteMove.isOra Vault.isOra (fun _ => ()) (ansW k) (2 * ·) := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · cases x with
    | ora z => rfl
    | fn f =>
      show ((fun a => (a, s)) <$> callFun f).via _ = _
      rw [Common.via_map]
      rfl
    | _ => cases hx
  · cases x with
    | ora z => exact ⟨rfl, by omega, fun _ => trivial⟩
    | fn f => exact weigh_call_fun f n
    | _ => cases hx
def ansV (_ : Unit) : (x : Vault G) → Prog ((StepCall G ⊕ SecretCall G) ⊕ Empty) (Two (Beneath G) Nothing) x.Reply
  | .ora z => .ask (.inl (.inl (.move (.online (.ora z))))) .ret
  | .sec (.ask f) _ => .ask (.inl (.inr (.ask f))) .ret
  | x => Prod.fst <$> (vault (G := G) true (Party G → Bytes) Win).host x ()
theorem reads_vault : (vault (G := G) true (Party G → Bytes) Win).Reads Vault.isOra Low.isOra (fun _ => ()) ansV id := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · cases x with
    | ora z => rfl
    | sec y free =>
      cases y with
      | ask f => rfl
      | _ => cases hx
    | _ => cases hx
  · cases x with
    | ora z => exact ⟨rfl, le_rfl, fun _ => trivial⟩
    | sec y free =>
      cases y with
      | ask f => exact ⟨rfl, le_rfl, fun _ => trivial⟩
      | _ => cases hx
    | _ => cases hx
abbrev Data (G : Setup) := List (ℕ × Bytes) × List (Place × Stated × ℕ) × List (Bytes × ℕ) × List (Party G × Bytes) × List (Party G × Bytes) ×
  List ℕ × List (ℕ × Bytes)
def shutOf (t : Data G) : HiddenStore G :=
  { seeds := fun _ _ => 0, disclosed := t.1, fixed := t.2.1, opened := t.2.2.1, cts := t.2.2.2.1, caps := t.2.2.2.2.1, shownKems := t.2.2.2.2.2.1
    shownPairs := t.2.2.2.2.2.2 }
def ansT (t : Data G × DrawnStreams) :
    (x : StepCall G ⊕ SecretCall G) → Prog (Act G ⊕ UniformCell) (Two Act.Reply UniformCell.Ans) (Beneath G x)
  | .inl (.move x) => .ask (.inl (.move x)) .ret
  | .inr (.ask f) => (((shutOf t.1).ask f).via (read t.2)).via fun c => .ask (.inr c) .ret
  | x => Prod.fst <$> (evenRelay k Win).host x ((shutOf t.1, t.2), [], [])
theorem own_weigh' (s : HiddenStore G) (H) (x : Place) (n : ℕ) : Weigh Act.isOra n (((s.own x).via (read H)).via
    fun y => (.ask (.inr y) .ret : Prog (Act G ⊕ UniformCell) (Two Act.Reply UniformCell.Ans) (UniformCell.Ans y))) (max n 1) := by
  unfold HiddenStore.own
  split <;> first | exact ⟨le_max_right _ _, fun _ => trivial⟩ | trivial
theorem reads_twin : (evenRelay k Win).Reads Low.isOra Act.isOra (fun s => (storeData s.1.1, s.1.2)) (ansT k) (max · 1) := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · rcases x with (b | y)
    · rcases b with (m | _ | _ | _)
      · cases m with
        | online a =>
          cases a with
          | ora z => rfl
          | _ => cases hx
        | _ => cases hx
      all_goals cases hx
    · cases y with
      | ask f =>
        show _ <$> ((fun a => (a, s.1)) <$> (s.1.1.ask f).via (read s.1.2)).via _ = _
        rw [Common.via_map]
        exact Law.bind_assoc ..
      | _ => cases hx
  · rcases x with (b | y)
    · rcases b with (m | _ | _ | _)
      · cases m with
        | online a =>
          cases a with
          | ora z => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
          | _ => cases hx
        | _ => cases hx
      all_goals cases hx
    · cases y with
      | ask f =>
        cases f with
        | g w y =>
          show Weigh _ _ (Prog.via _ (Prog.via _ (HiddenStore.ask _ (.g w y)))) _
          dsimp only [HiddenStore.ask]
          split
          · exact own_weigh' ..
          · split
            exacts [own_weigh' .., ⟨le_max_right _ _, fun _ => trivial⟩]
        | hash y => exact ⟨le_max_right _ _, fun _ => trivial⟩
        | prf a b y =>
          show Weigh _ _ (Prog.via _ (Prog.via _ (HiddenStore.ask _ (.prf a b y)))) _
          dsimp only [HiddenStore.ask]
          split
          exacts [own_weigh' .., ⟨le_max_right _ _, fun _ => trivial⟩]
      | _ => cases hx
theorem reads_reducer : ∃ ans, (reducer k Win).Reads ByteMove.isOra Act.isOra (fun s => (storeData s.2.2.1.1, s.2.2.1.2)) ans
    (fun n => 2 * max n 1) := by
  have h := (tools.solves _ _ _ _ _ _ _ _ _ (wire k Win) ByteMove.isOra Vault.isOra _ _ _ (reads_wire k)).2.1 _ _ _ _ _ _ Act.isOra
    _ _ _ ((tools.solves _ _ _ _ _ _ _ _ _ _ Vault.isOra Low.isOra _ _ _ reads_vault).2.1 _ _ _ _ _ _ Act.isOra _ _ _
      (reads_twin k))
  exact ⟨_, fun s x hx => h.host s x hx, fun t x n hx => h.weigh ((), (), t) x n hx⟩

section
variable {c : Cell → Bool}
theorem each_calls (m : ℕ) {n : ℕ} (f : Fin m → Sh β) (h : ∀ i, Law.Calls c (f i) n) : Law.Calls c (each m f) (m * n) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    exact calls_le (n := n) (m := m * n) (h 0) (fun _ => calls_le (n := m * n) (m := 0) (ih _ fun i => h i.succ) (fun _ => trivial)
      (by omega)) (by rw [Nat.succ_mul]; omega)
theorem own1 (s : HiddenStore G) (x : Place) : Law.Calls c (s.own x) 1 := by
  dsimp only [HiddenStore.own]
  split <;> first | exact Law.calls_map.2 (calls_one _) | exact calls_one _
theorem ask1 (s : HiddenStore G) (f : Fun) : Law.Calls c (s.ask f) 1 := by
  cases f with
  | g w y =>
    dsimp only [HiddenStore.ask]
    split
    · exact own1 ..
    · split
      exacts [own1 .., calls_one _]
  | hash y => exact calls_one _
  | prf a b y =>
    dsimp only [HiddenStore.ask]
    split
    exacts [own1 .., calls_one _]
theorem prf1 (s : HiddenStore G) (kind : Fin 4) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Law.Calls c (s.prfAt kind e w y) 1 := by
  cases e with
  | inl n => exact calls_one _
  | inr b => exact (ask1 s (.prf b (label w) (encode y)) :)
theorem kem1 (s : HiddenStore G) (e : ℕ ⊕ Bytes) (y : List Bytes) : Law.Calls c (s.kemAt e y) 1 := by
  cases e with
  | inl n =>
    dsimp only [HiddenStore.kemAt, Sum.elim_inl]
    split_ifs
    exacts [(ask1 s (.prf _ (label "pair") (encode y)) :), calls_one _]
  | inr b => exact (ask1 s (.prf b (label "pair") (encode y)) :)
theorem gAt1 (s : HiddenStore G) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Law.Calls c (s.gAt e w y) 1 := by
  cases e with
  | inl n => exact own1 _ _
  | inr b => exact (ask1 s (.g (label w) (encode (b :: y))) :)
theorem draws1 (s : HiddenStore G) (x : Place) (h : Bool) : Law.Calls c (s.draws x h) 1 := by
  dsimp only [HiddenStore.draws]
  split
  · trivial
  · split_ifs
    · exact Law.calls_map.2 (own1 _ _)
    · exact Law.calls_map.2 (calls_sample _)
theorem fresh0 (n : ℕ) : Law.Calls c (fresh n : Sh Bytes) 0 := Law.calls_map.2 (calls_sample _)
theorem fold0 {ι σ : Type} {f : σ → ι → Sh σ} (h : ∀ s i, Law.Calls c (f s i) 0) : ∀ (l : List ι) s, Law.Calls c (l.foldlM f s) 0
  | [], _ => trivial
  | i :: l, s => calls0_bind (h s i) fun s' => fold0 h l s'
theorem fall0 (s : HiddenStore G) (h set pads) : Law.Calls c (s.fall h set pads : Sh _) 0 := by
  refine calls0_bind (fold0 (fun s e => ?_) _ _) fun _ => calls0_bind (fold0 (fun s e => ?_) _ _) fun _ =>
    calls0_bind (fold0 (fun s e => Law.calls_map.2 (fresh0 _)) _ _) fun _ => trivial
  · split_ifs
    exacts [trivial, Law.calls_map.2 (fresh0 _)]
  · unfold HiddenStore.name
    split_ifs
    exacts [trivial, Law.calls_map.2 (fresh0 _)]
end
theorem up8 {Q : Type} {R : Q → Type} {c} {p : Prog Q R β} (h : Law.Calls c p 1) : Law.Calls c p 8 := Law.calls_mono h (by norm_num)
theorem shut_calls (s : HiddenStore G) (x : SecretCall G) : Law.Calls (fun _ => true) (s.answer k x) 8 := by
  cases x with
  | ask f => exact up8 (Law.calls_map.2 (ask1 s f))
  | hash y => exact up8 (Law.calls_map.2 (calls_one _))
  | hedge y n => trivial
  | source => trivial
  | nonce => exact Law.calls_map.2 (Law.calls_map.2 (calls_sample _))
  | seed => trivial
  | enc h =>
    cases h with
    | inl h =>
      dsimp only [HiddenStore.answer]
      cases s.owner
      exacts [trivial, Law.calls_map.2 (calls_sample _)]
    | inr key => exact Law.calls_map.2 (calls_sample _)
  | pair h ct n x y =>
    dsimp only [HiddenStore.answer]
    refine Law.calls_map.2 ?_
    split
    · exact calls_le (n := 1) (m := 1) (kem1 ..) (fun _ => calls_le (n := 1) (m := 0) (kem1 ..) (fun _ => trivial) le_rfl) (by norm_num)
    · split_ifs
      exacts [trivial, up8 (Law.calls_map.2 (kem1 ..))]
  | outside h ct y => exact up8 (Law.calls_map.2 (kem1 ..))
  | run n y =>
    dsimp only [HiddenStore.answer]
    refine Law.calls_map.2 ?_
    split
    · exact up8 (Law.calls_map.2 (prf1 ..))
    · split_ifs
      exacts [up8 (Law.calls_map.2 (own1 ..)), trivial]
  | tag n y => exact up8 (Law.calls_map.2 (prf1 ..))
  | check n y τ =>
    dsimp only [HiddenStore.answer]
    split_ifs
    exacts [trivial, up8 (Law.calls_map.2 (prf1 ..))]
  | commitHash n key y => exact up8 (Law.calls_map.2 (gAt1 ..))
  | onlinePad n y h =>
    dsimp only [HiddenStore.answer]
    cases s.pairs.getD n (.inr [])
    exacts [up8 (draws1 ..), up8 (Law.calls_map.2 (prf1 ..))]
  | draws n x =>
    dsimp only [HiddenStore.answer]
    cases x.input
    · trivial
    · cases s.names.getD n (.inr [])
      exacts [up8 (draws1 ..), up8 (Law.calls_map.2 (gAt1 ..))]
  | dither n y r =>
    dsimp only [HiddenStore.answer]
    split_ifs
    exacts [Law.calls_map.2 (calls_sample _), Law.calls_map.2 (each_calls 8 (n := 1) _ fun _ => gAt1 ..)]
  | wide n =>
    dsimp only [HiddenStore.answer]
    split_ifs
    exacts [Law.calls_map.2 (calls_sample _), Law.calls_mono (Law.calls_map.2 (each_calls 4 (n := 1) _ fun _ => gAt1 ..)) (by norm_num)]
  | disclose n l =>
    dsimp only [HiddenStore.answer]
    split
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.disclosed.lookup _
      exacts [Law.calls_mono (fresh0 _) (Nat.zero_le _), trivial]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · dsimp only [HiddenStore.answer]
      cases x.input
      · trivial
      · cases s.names.getD n (.inr [])
        exacts [up8 (Law.calls_map.2 (prf1 s 2 (.inl _) ..)), up8 (Law.calls_map.2 (gAt1 s (.inr _) ..))]
    · exact up8 (Law.calls_map.2 (prf1 ..))
  | fall h set pads => exact Law.calls_mono (fall0 s h set pads) (Nat.zero_le _)

theorem streams0 (x : Cell) (H : DrawnStreams) : Law.Calls (fun _ => true) (streams x H) 0 := by
  unfold streams
  cases H.dlookup x
  · exact Law.calls_map.2 (calls_sample _)
  · trivial
theorem fill0 : ∀ (l : List Cell) (H : DrawnStreams), Law.Calls (fun _ => true) (fill l H) 0
  | [], _ => trivial
  | x :: l, H => calls_le (n := 0) (m := 0) (streams0 x H) (fun _ => fill0 l _) le_rfl
theorem cell1 (c : Cell) (H : DrawnStreams) : Law.Calls (fun _ => true) (cell c H) 1 := by
  cases c
  · exact Law.calls_map.2 (calls_one _)
  · exact Law.calls_map.2 (calls_one _)
  all_goals exact Law.calls_mono (streams0 ..) (Nat.zero_le _)
theorem serve_calls {p : Sh β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (H : DrawnStreams) :
    Law.Calls (fun _ => true) (p.serve cell H) n := by
  induction p generalizing n H with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb) H
  | ask y g ih =>
    have h1 : 1 ≤ n := by simpa using h.1
    exact calls_le (n := 1) (m := n - 1) (cell1 y H) (fun r => ih r.1 (by simpa using h.2 r.1) r.2) (by omega)
theorem read_calls {p : Sh β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (H : DrawnStreams) :
    Law.Calls (fun _ => true) (p.via (read H)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih =>
    have h1 : 1 ≤ n := by simpa using h.1
    refine calls_le (n := 1) (m := n - 1) ?_ (fun r => ih r (by simpa using h.2 r)) (by omega)
    cases y; exacts [calls_one _, calls_one _, trivial, trivial]
theorem answer_calls (x : SecretCall G) (s : HiddenStore G × DrawnStreams) : Law.Calls (fun _ => true) (answer k x s) 8 := by
  have u : Law.Calls (fun _ => true) (do
      let (y, H) ← (s.1.answer k x).serve cell s.2; pure (y.1, y.2, ← fill (due y.2) H) : OnCells (x.Reply × HiddenStore G × DrawnStreams)) 8 :=
    calls_le (n := 8) (m := 0) (serve_calls (shut_calls k s.1 x) _) (fun _ => calls_le (n := 0) (m := 0) (fill0 ..) (fun _ => trivial) le_rfl) le_rfl
  cases x
  case ask f => exact up8 (Law.calls_map.2 (read_calls (ask1 s.1 f) _))
  all_goals exact u
theorem via_up {Q Z : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool} {p : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (Sum.elim c fun _ => true) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The oracle calls for one call below the vault. -/
def marks : StepCall G ⊕ SecretCall G → ℕ | .inl (.fall _) => 0 | .inl _ => 3 | .inr _ => 8
theorem relay_marks (y : StepCall G ⊕ SecretCall G) (t : (evenRelay k Win).σ) :
    Law.Calls (Sum.elim Act.isOra fun _ => true) ((evenRelay k Win).host y t) (marks y) := by
  rcases y with y | y
  · refine Law.calls_map.2 (via_up ?_)
    cases y with
    | fall j => exact ⟨le_rfl, fun _ => trivial⟩
    | sends => trivial
    | _ => exact passOn_calls ..
  · exact Law.calls_map.2 (calls_via_side Act.isOra (answer_calls k y t.1))
theorem relay_moves (c : Act G → Bool) (y) (t : (evenRelay k Win).σ) : Law.Calls (onBelow c) ((evenRelay k Win).host y t) (upward y) := by
  rcases y with y | y
  · refine Law.calls_map.2 (calls_via_inl _ _ _ ?_)
    cases y with
    | fall j => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    | sends => trivial
    | _ => exact passOn_calls ..
  · exact Law.calls_map.2 (calls_side ..)
theorem reducer_marks (hk : k.Ok) :
    (reducer k Win).Steps ByteMove.isOra (Sum.elim Act.isOra fun _ => true) (fun s => Inv s.1) (2 ^ 22) := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  · exact fun _ _ _ m => nomatch m
  refine spends_serve_all ((vault true _ Win).comp (evenRelay k Win)) Act.isOra (Count.weight 8 3 0) (fun _ => 0) (fun z => z.elim)
    (fun y t => Law.calls_map.2 (Law.calls_iff.2 ?_)) s.2
    (wspends_via _ (answer_spends hk.1 x o s.1 i (Count.weight 8 3 0) 8 8 (2 ^ 19) _ (fun v o => ?_) (fun v _ e u => ?_)
      (fun v l e h => ?_) (fun h _ _ => ?_) (by norm_num)))
  · exact spends_serve_all (evenRelay k Win) Act.isOra marks (fun _ => 0) (fun z => z.elim) (relay_marks k) t.2 (P := fun _ => True)
      (wspends_bind.2 ((wspends_via marks (vault_weighs (a := 8) (b := 3) (f := 0) (fun _ => le_rfl) (fun y => by cases y <;> simp [marks])
        (fun _ => le_rfl) true y)).imp fun _ _ _ => trivial))
  · cases v <;> first | exact le_rfl | exact (by decide : 3 ≤ 8) | cases o
  · cases v <;> first | exact le_rfl | exact (by decide : 3 ≤ 8) | exact u.elim | cases e
  · have p := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    have h5 : l.task.partyList.length ≤ 256 := by rw [List.length_append] at h1; omega
    cases v <;> cases e <;> simp only [Count.weight] <;> omega
  · simp [Count.weight]
theorem reducer_moves (hk : k.Ok) : (reducer k Win).Steps ByteMove.isOra (onBelow (!Act.isOra ·)) (fun s => Inv s.1)
    (2 ^ 17 + univ.sup fun h => #(k.places h)) :=
  low_steps true k hk (evenRelay k Win) _ upward 0 3 1 _ (fun _ => le_rfl) (fun y => by cases y <;> simp [upward]) (fun _ => le_rfl)
    (relay_moves k _) (fun _ _ _ => trivial) (fun _ _ => trivial) (by omega) fun h => by
      have : #(k.places h) ≤ univ.sup fun h => #(k.places h) := le_sup (f := fun h => #(k.places h)) (mem_univ h); omega
theorem leads_twin (hk : k.Ok) : ShapedAbove (reducer k Win) ByteMove.isOra Act.isOra (fun s => (storeData s.2.2.1.1, s.2.2.1.2))
    (fun _ => True) (fun n => 2 * max n 1) (2 ^ 22) (2 ^ 17 + univ.sup fun h => #(k.places h)) 1 False :=
  let ⟨ans, r⟩ := reads_reducer k
  ⟨ans, _, r, reducer_marks k hk, reducer_moves k hk, fun _ _ => trivial, False.elim⟩
end MoulinHelped.Adaptive.OnBytes.Circuits
