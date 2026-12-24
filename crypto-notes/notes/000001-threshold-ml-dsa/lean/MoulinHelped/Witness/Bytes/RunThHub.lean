import MoulinHelped.Witness.Bytes.CtlAtBase
import MoulinHelped.Witness.Bytes.PartAlone
import MoulinHelped.Witness.Bytes.RunHub
import MoulinHelped.Witness.Bytes.RunTale
import MoulinHelped.Witness.OnBytes.RunIdealStart
open Common.Hop MoulinHelped.Approvals MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness.WitbRunTh
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup} (k : Kit G)
theorem start_refused (j : Party G) (data v K roster seats name T x : Bytes) (d : Hosts G)
    (hp : decodeParts data = some [v, [2], K, roster, seats, name, T, x]) (hd : ∀ e ∈ d.disk, e.2.committee ≠ roster) :
    Approvals.answer k (.inr (.start j data)) d = .ret (none, d) := by
  have hr : d.read k (k.host j) roster = none := by
    unfold Hosts.read
    rw [List.find?_eq_none]
    intro e he
    simp [hd e he]
  show starting k j data d = _
  unfold starting
  simp (config := { decide := true }) only [Join.d_bind, gg_get, gg_ret_bind, hp, ite_true, true_or, Approvals.need, gg_pure,
    hr, Option.filter, Option.map, false_and, decide_false, Bool.false_eq_true, if_false, gg_fail]
variable {L : ℕ}
theorem goes_start_refused {g : (z : (whole k L).Z) → (whole k L).V z} {d : Hosts G} {z : (game k L).σ} {l : Seen (flagOr k L).V}
    {γ : Type} {j : Party G} {data v K roster seats name T x : Bytes} (hp : decodeParts data = some [v, [2], K, roster, seats, name, T, x])
    (hd : ∀ e ∈ d.disk, e.2.committee ≠ roster) {f : (ByteMove.start (G := G) j data).Reply → Prog (Call G) Reply γ} {a : γ}
    {l₀ : Seen (flagOr k L).V} (t₀ : Tabled g l₀ l)
    (h : ∀ l', Tabled g l₀ l' → ∃ l'', Tabled g l₀ l'' ∧ Goes (whole k L) g ((d, z), l') (f none) a ((d, z), l'')) :
    ∃ l'', Tabled g l₀ l'' ∧ Goes (whole k L) g ((d, z), l) (.ask (.inr (.start j data)) f) a ((d, z), l'') := by
  have w : Walk k L g (Approvals.answer k (.inr (.start j data)) d) z (none, d) z := by
    rw [start_refused k j data v K roster seats name T x d hp hd]; exact ⟨rfl, rfl⟩
  obtain ⟨l', st, t⟩ := wk_walk k w l
  obtain ⟨l'', t', u⟩ := h l' (tabled_trans t₀ t)
  exact ⟨l'', t', goes_ask st u⟩
end MoulinHelped.OnBytes.Witness.WitbRunTh
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (kit)
abbrev T3 := ByteMove.Run.Tri
theorem th_via_call {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (x : Q) :
    (call x : Prog Q R (R x)).via h = (h x).bind Prog.ret := rfl
def thAct (key : KeyInfo) (M : Finset (Party T3)) : ByteBlame.CorruptReply T3 := ⟨fun _ => [], M, key, [], [], 0, none, false, textSearch, ∅, false, 0⟩
def thTail (key : KeyInfo) : Prog (Play T3) Play.Reply Aim :=
  .ask (.inr (thAct key ∅)) fun _ => .ask (.inr (thAct key ∅)) fun _ => .ask (.inr (thAct key univ)) fun _ => .ret far
theorem th_two (rule refuse : Bool) (a₀ a₁ : ByteBlame.CorruptReply T3) (g : Option (Question T3) → Prog (Play T3) Play.Reply Aim)
    (s : Log T3) : meetC kit rule refuse (.ask (.inr a₀) fun _ => .ask (.inr a₁) g) (coordinator 1) s =
      upToC kit rule (fun h s => meetC kit rule refuse (g (asked h)) h s)
        (caHubMap <$> ((caLife (caUp a₀ s) (caK (caUp a₀ s)) 0 {} (caUp a₁ { s with cut := ∅ }) >>= fun r =>
          pure ((caUp a₀ s).key, r)) ([], ∅))) { { s with cut := ∅ } with cut := ∅ } := by
  rw [ca_hub]
  simp only [ca_life]
  rfl
theorem th_each_T3 {β : Type} (f : Party T3 → ByteBlame.Coordinator T3 β) :
    each T3.n f = f caS0 >>= fun a => each 2 (fun i : Fin 2 => f ⟨i.val + 1, by have := i.2; simp [T3, Witness.trio]; omega⟩) >>=
      fun v => (pure (Fin.cons a v) : ByteBlame.Coordinator T3 (Fin T3.n → β)) := rfl
theorem th_count (m : ByteBlame.CoordRuns T3) : (count : ByteBlame.Coordinator T3 ℕ) m = .ask (.inr none) fun y => .ret (y, m) := rfl
theorem th_modify (f : ByteBlame.CoordRuns T3 → ByteBlame.CoordRuns T3) (m : ByteBlame.CoordRuns T3) :
    (modify f : ByteBlame.Coordinator T3 Unit) m = .ret ((), f m) := rfl
theorem th_hear (v : ByteBlame.View T3) (m : ByteBlame.CoordRuns T3) :
    (ByteBlame.askCorrupt v : ByteBlame.Coordinator T3 (ByteBlame.CorruptReply T3)) m = .ask (.inr (some (m, v))) fun y => .ret (y, m) := rfl
theorem th_in3 (j : Party T3) (key : KeyInfo) (K : Size) :
    (j ∈ (Task.batch [caS0, caS1, caS2].toFinset key K).parties \ T3.corrupt) = True := by
  simp only [Task.parties, eq_iff_iff, iff_true]
  refine Finset.mem_sdiff.2 ⟨?_, by rw [show T3.corrupt = ∅ from rfl]; exact Finset.notMem_empty _⟩
  have : j.val < 3 := j.2
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, caS0, caS1, caS2]
  rcases j with ⟨v, hv⟩
  interval_cases v <;> simp
theorem th_up_q {α β : Type} (rule : Bool) (F : CoordinatorProg T3 β → Log T3 → Prog (Call T3) Reply α) (q : Question T3)
    (f : ByteBlame.CorruptReply T3 → CoordinatorProg T3 β) (s : Log T3) :
    upToC kit rule F (.ask (.inr (some q)) f) s = F (.ask (.inr (some q)) f) s := rfl
theorem th_up_ret {α β : Type} (rule : Bool) (F : CoordinatorProg T3 β → Log T3 → Prog (Call T3) Reply α) (y : β) (s : Log T3) :
    upToC kit rule F (.ret y) s = F (.ret y) s := rfl
theorem th_meet_q {β : Type} (rule refuse : Bool) (a : ByteBlame.CorruptReply T3) (g : Option (Question T3) → Prog (Play T3) Play.Reply Aim)
    (q : Question T3) (f : ByteBlame.CorruptReply T3 → CoordinatorProg T3 (β × List ℕ)) (s : Log T3) :
    meetC kit rule refuse (.ask (.inr a) g) (.ask (.inr (some q)) f) s =
      upToC kit rule (fun h s => meetC kit rule refuse (g (asked h)) h s) (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ } := rfl
theorem th_meet_ret {β : Type} (rule refuse : Bool) (a : Aim) (y : β × List ℕ) (s : Log T3) :
    meetC kit rule refuse (.ret a) (.ret y) s = .ret (a, some y.1, s.odd) := rfl
theorem th_decode (x : Dig) (T : Finset ℕ) (hT : #T ≤ 3) : decodeParts (encode [text "moulin-h-1", le 1 2, le 1 4, [],
    counted (List.map T3.point [caS0, caS1, caS2]), [], counted (T.sort (· ≤ ·)), List.ofFn x]) =
    some [text "moulin-h-1", le 1 2, le 1 4, [], counted (List.map T3.point [caS0, caS1, caS2]), [], counted (T.sort (· ≤ ·)),
      List.ofFn x] := by
  refine ByteMove.Run.Ideal.decode_short (by simp) ?_
  have hc : (counted (T.sort (· ≤ ·))).length ≤ 64 := by simp [counted, le, Finset.length_sort]; omega
  simp only [List.forall_mem_cons, List.length_ofFn, hc]
  decide
theorem th_chosen_card (key : KeyInfo) : #(chosenSigners key.committee [caS0, caS1, caS2] (∅ : Finset (Party T3))) ≤ 3 := by
  unfold chosenSigners
  refine Finset.card_image_le.trans ?_
  split
  · simp
  · exact (List.toFinset_card_le _).trans (by simp)
theorem th_some3 (key : KeyInfo) (K : Size) : ({ silent := (Task.batch [caS0, caS1, caS2].toFinset key K).partyList } : Finding T3).Nonempty = True :=
  eq_true (th_some [caS0, caS1, caS2] (by simp))
theorem th_upd_ora (rule : Bool) (s : Log T3) (rho : Shared.Gauss.Key) (y : (ByteMove.ora (G := T3) (.a rho)).Reply) :
    caUpd kit rule s (.ora (.a rho)) y = s := by
  have hR : ¬ Rare (ByteMove.ora (G := T3) (.a rho)) y := fun h => h
  rcases s with ⟨a, b, c, e⟩
  unfold caUpd
  rw [decide_eq_false hR, Bool.or_false]
  cases rule <;> simp [Log.after, Holds]
theorem th_upd_hash (rule : Bool) (s : Log T3) (x : Bytes) (y : (ByteMove.fn (G := T3) (.hash x)).Reply) :
    caUpd kit rule s (.fn (.hash x)) y = s := by
  have hR : ¬ Rare (ByteMove.fn (G := T3) (.hash x)) y := fun h => h
  rcases s with ⟨a, b, c, e⟩
  unfold caUpd
  rw [decide_eq_false hR, Bool.or_false]
  cases rule <;> simp [Log.after, Holds]
theorem th_upd_start (rule : Bool) (s : Log T3) (j : Party T3) (data : Bytes) :
    caUpd kit rule s (.start j data) none = s := by
  have hR : ¬ Rare (ByteMove.start (G := T3) j data) none := fun h => h
  rcases s with ⟨a, b, c, e⟩
  unfold caUpd
  rw [decide_eq_false hR, Bool.or_false]
  cases rule <;> simp [Log.after, Holds]
def thFound (key : KeyInfo) : Finding T3 := { silent := (Task.batch [caS0, caS1, caS2].toFinset key 4).partyList }
def thAcc (key : KeyInfo) (M : List (Finset (Party T3))) : Account T3 :=
  ((key, Selector.note key.committee ({ matched := M, allowed := [caS0, caS1, caS2] } : Selector T3) [caS0, caS1, caS2] (thFound key),
    [([caS0, caS1, caS2], thFound key)], univ), [])
theorem thg_ret' {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {d : Hosts T3} {z : (game kit Lv).σ}
    {l l₀ : Seen (flagOr kit Lv).V} {γ : Type} {a a' : γ} (e : a = a') (t : Tabled g l₀ l) :
    ∃ l'', Tabled g l₀ l'' ∧ Goes (whole kit Lv) g ((d, z), l) (.ret a) a' ((d, z), l'') := by
  subst e; exact thg_ret kit t
theorem th_hub (Lv : ℕ) (g : (z : (whole kit Lv).Z) → (whole kit Lv).V z) (rule refuse : Bool) (key : KeyInfo) (hk : key.committee = 0)
    (d : Hosts T3) (z : (game kit Lv).σ) (l : Seen (flagOr kit Lv).V) (s : Log T3)
    (hd : ∀ e ∈ d.disk, e.2.committee ≠ []) : ∃ M, ∃ l'', Tabled g l l'' ∧
      Goes (whole kit Lv) g ((d, z), l) (meetC kit rule refuse (thTail key) (coordinator 1) s) (far, some (thAcc key M), s.odd) ((d, z), l'') := by
  obtain ⟨M, hM⟩ := ca_life_pick (caUp (thAct key ∅) s) (caUp (thAct key ∅) { s with cut := ∅ }) (caK (caUp (thAct key ∅) s)) 0 hk rfl
  refine ⟨M, ?_⟩
  unfold thTail
  rw [th_two]
  rw [hM]
  simp only [show caK (caUp (thAct key ∅) s) = 4 from rfl, caBranch, ByteBlame.batch, ca_sbind, ByteBlame.oracles, th_via_call,
    ca_bind_ask, ca_bind_ret, ca_map_ask, ca_map_ret, ca_up_move, th_upd_ora]
  refine thg_ora kit (L := Lv) (g := g) (d := d) (z := z) (l := l) (o := Box.Ora.a (thAct key ∅).key.rho) (tabled_refl g l)
    (fun l₁ t₁ => ?_)
  simp only [hashAt, th_smap, th_move, ca_map_ask, ca_map_ret, ca_bind_ask, ca_bind_ret, ca_up_move, th_upd_hash]
  refine thg_hash kit (L := Lv) (g := g) (d := d) (z := z) (l := l₁) t₁ (fun l₂ t₂ => ?_)
  refine thg_hash kit (L := Lv) (g := g) (d := d) (z := z) (l := l₂) t₂ (fun l₃ t₃ => ?_)
  obtain ⟨m, kk, hmem⟩ : ∃ m kk, Plan.party (Task.batch [caS0, caS1, caS2].toFinset (thAct key ∅).key ⟨if false = true then 4 else 4, 0, 0, chosenSigners (thAct key ∅).key.committee [caS0, caS1, caS2] (thAct key ∅).signers⟩)
      (Task.batch [caS0, caS1, caS2].toFinset (thAct key ∅).key ⟨if false = true then 4 else 4, 0, 0, chosenSigners (thAct key ∅).key.committee [caS0, caS1, caS2] (thAct key ∅).signers⟩).plan caS0 = .send m kk := ⟨_, _, rfl⟩
  rw [hmem]
  simp only [ByteBlame.coordBeforeCommit, ByteBlame.gather, ca_sbind, th_each_T3, each, th_in3, ite_true, th_count, th_move,
    th_modify, th_hear, ca_bind_ask, ca_bind_ret, pure, StateT.pure, ca_map_ask, ca_up_move, ca_up_count,
    Bool.false_eq_true, ite_self, thAct]
  refine WitbRunTh.goes_start_refused kit (L := Lv) (g := g) (d := d) (z := z) (l := l₃) (th_decode _ _ (th_chosen_card _)) (fun e he => hd e he) t₃ (fun l₄ t₄ => ?_)
  refine WitbRunTh.goes_start_refused kit (L := Lv) (g := g) (d := d) (z := z) (l := l₄) (th_decode _ _ (th_chosen_card _)) (fun e he => hd e he) t₄ (fun l₅ t₅ => ?_)
  refine WitbRunTh.goes_start_refused kit (L := Lv) (g := g) (d := d) (z := z) (l := l₅) (th_decode _ _ (th_chosen_card _)) (fun e he => hd e he) t₅ (fun l₆ t₆ => ?_)
  simp only [th_upd_start]
  simp only [th_up_q, th_meet_q, ca_bind_ret, Finset.mem_union,
    Finset.mem_univ, true_or, ite_true, th_taken, th_some3, pure, StateT.pure]

  simp only [ByteBlame.lifetime, Sum.getLeft?, Option.elim, caHubMap, ca_map_ret, ca_bind_ret, th_up_ret, th_meet_ret, pure, StateT.pure]
  refine thg_ret' (Lv := Lv) (g := g) (d := d) (z := z) (l := l₆) ?_ t₆
  refine Prod.ext rfl (Prod.ext (congrArg some (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl)) ?_)
  · exact Finset.eq_univ_of_forall fun j => by simp only [Finset.mem_union, Finset.mem_univ, true_or, or_true]
  · rfl
end MoulinHelped.OnBytes.Witness
