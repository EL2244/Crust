import MoulinMajority.Witness.Bytes.CtlAtBase
import MoulinMajority.Witness.Bytes.PartAlone
import MoulinMajority.Witness.Bytes.RunHub
import MoulinMajority.Witness.Bytes.RunTale
import MoulinMajority.Witness.OnBytes.RunIdealStart
open Common.Hop MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (kit)
abbrev T3 := ByteMove.Run.Tri
theorem th_via_call {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (x : Q) :
    (call x : Prog Q R (R x)).via h = (h x).bind Prog.ret := rfl
def thAct (key : KeyInfo) (M : Finset (Party T3)) : ByteBlame.CorruptReply T3 := ⟨fun _ => [], M, key, [], [], 0, none, false, textSearch⟩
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
theorem th_decode (x : Dig) : decodeParts (encode [text "moulin-m-1", le 1 2, le 1 4, [], counted (List.map T3.point [caS0, caS1, caS2]),
    [], List.ofFn x]) = some [text "moulin-m-1", le 1 2, le 1 4, [], counted (List.map T3.point [caS0, caS1, caS2]), [], List.ofFn x] :=
  ByteMove.Run.Ideal.decode_short (by simp) (by simp only [List.forall_mem_cons, List.length_ofFn]; decide)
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
  obtain ⟨m, kk, hmem⟩ : ∃ m kk, Plan.party (Task.batch [caS0, caS1, caS2].toFinset (thAct key ∅).key ⟨if false = true then 4 else 4, 0, 0⟩)
      (Task.batch [caS0, caS1, caS2].toFinset (thAct key ∅).key ⟨if false = true then 4 else 4, 0, 0⟩).plan caS0 = .send m kk := ⟨_, _, rfl⟩
  rw [hmem]
  simp only [ByteBlame.coordBeforeCommit, ByteBlame.gather, ca_sbind, th_each_T3, each, th_in3, ite_true, th_count, th_move,
    th_modify, th_hear, ca_bind_ask, ca_bind_ret, pure, StateT.pure, ca_map_ask, ca_up_move, ca_up_count,
    Bool.false_eq_true, ite_self, thAct]
  refine thg_start kit (L := Lv) (g := g) (d := d) (z := z) (l := l₃) (th_decode _) (fun e he => hd e he) t₃ (fun l₄ t₄ => ?_)
  refine thg_start kit (L := Lv) (g := g) (d := d) (z := z) (l := l₄) (th_decode _) (fun e he => hd e he) t₄ (fun l₅ t₅ => ?_)
  refine thg_start kit (L := Lv) (g := g) (d := d) (z := z) (l := l₅) (th_decode _) (fun e he => hd e he) t₅ (fun l₆ t₆ => ?_)
  simp only [th_upd_start]
  simp only [th_up_q, th_meet_q, ca_bind_ret, Finset.mem_union,
    Finset.mem_univ, true_or, ite_true, th_taken, th_some3, pure, StateT.pure]

  simp only [ByteBlame.lifetime, Sum.getLeft?, Option.elim, caHubMap, ca_map_ret, ca_bind_ret, th_up_ret, th_meet_ret, pure, StateT.pure]
  refine thg_ret' (Lv := Lv) (g := g) (d := d) (z := z) (l := l₆) ?_ t₆
  refine Prod.ext rfl (Prod.ext (congrArg some (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl)) ?_)
  · exact Finset.eq_univ_of_forall fun j => by simp only [Finset.mem_union, Finset.mem_univ, true_or, or_true]
  · rfl
end MoulinMajority.OnBytes.Witness
