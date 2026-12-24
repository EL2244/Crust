import MoulinHelped.Adaptive.Counted.Witness.Met
import MoulinHelped.Adaptive.Counted.Witness.Replies
import MoulinHelped.Adaptive.Counted.Witness.Whole
import MoulinHelped.Adaptive.Witness.RoundRoad
/-! # A short path whose vectors are short can be walked by tidy calls -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 600
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Front
open MoulinHelped.Adaptive.Witness (Path)
variable {G : Setup} {B n : ℕ} {z : Stand G} {g D x pre}

/-- The act meets the bounds on tidy calls, but for those on the numbers of runs and keys. -/
def Near (B : ℕ) : Act G → Prop
  | .move (.start _ t) => t.receivers = ∅
  | .move (.reply _ r p) | .move (.online (.next _ r p)) => ∃ (c : Cast G) (o : Direct G), (c.Tidy B ∧ o.Tidy) ∧ c.read = r ∧ o.read = p
  | .move (.online (.fastSign _ ts m v)) => (ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32) ∧ (code m).size ≤ B ∧ Short v
  | .move (.online (.fastNext _ r v)) => (∃ c : Cast G, c.Tidy B ∧ c.read = r) ∧ Short v
  | .fall _ => True | _ => False
/-- Such an act is that of a tidy call, or it names no run and no stored key and changes nothing. -/
theorem near_step (hG : Given G D x pre) (h : Front.Reached B n z) (hn : n ≤ 2 ^ 256) {a : Act G} (u : Near B a) :
    (∃ c : Call G, c.Tidy B ∧ ¬ c.isOra ∧ c.act = a) ∨ ∃ r, z.answer a = pure (r, z) := by
  obtain ⟨l₁, l₂, keys⟩ := named G B n z hG.1 h
  have far {α : Type} {l : List α} (e : l.length ≤ n) (c : ℕ) : c < 2 ^ 256 ∨ l[c]? = none :=
    (lt_or_ge c _).imp_right fun v => List.getElem?_eq_none (e.trans (hn.trans v))
  rcases a with (⟨j, t⟩ | ⟨c, r, p⟩ | _ | _ | (_ | ⟨c, r, p⟩ | _ | _ | ⟨c, ts, m, v⟩ | ⟨c, r, v⟩ | _)) | j <;> try exact u.elim
  · by_cases ok : t.Ok ∧ j ∈ t.parties ∧ (z.s.share t j).isSome
    · refine .inl ⟨.start j t [], ⟨tasks G D x pre hG t ok.1 ?_, Nat.zero_le _⟩, nofun, rfl⟩
      have key {k : KeyInfo} (e : ((z.s.stored.find? fun y => y.1 = j ∧ y.2.1 = k).map (·.2.2)).isSome) : k.runNo < 2 ^ 256 ∧ k.keyNo < 2 ^ 256 := by
        obtain ⟨y, m, q⟩ := List.find?_isSome.1 (Option.isSome_map.symm.trans e)
        exact (of_decide_eq_true q).2 ▸ keys hn y m
      cases t
      exacts [trivial, key (by simpa only [State.share, if_pos ok.2.1] using ok.2.2), key (by simpa only [State.share, if_pos ok.2.1] using ok.2.2)]
    · refine .inr ⟨.quiet, ?_⟩
      simp only [Stand.answer, Stand.move, begin, mode, StateT.run, bind, StateT.bind, pure, Prog.bind]
      rw [if_neg fun v => ok ⟨v.1, by simpa [show t.receivers = ∅ from u] using (mem_sdiff.1 v.2.1).1, v.2.2.2⟩]; rfl
  · obtain ⟨w, o, ⟨a, b⟩, rfl, rfl⟩ := u
    exact (far l₁ c).imp (fun v => ⟨.reply c w o [], ⟨v, a, b, Nat.zero_le _⟩, nofun, rfl⟩) fun v =>
      ⟨.quiet, by simp only [Stand.answer, Stand.move, host, answer, v]; rfl⟩
  · obtain ⟨w, o, ⟨a, b⟩, rfl, rfl⟩ := u
    exact (far l₂ c).imp (fun v => ⟨.next c w o [], ⟨v, a, b, Nat.zero_le _⟩, nofun, rfl⟩) fun v =>
      ⟨.quiet, by simp only [Stand.answer, Stand.move, host, answer, StateT.run_map]; simp only [mode, StateT.run, State.answer, v]; rfl⟩
  · exact (far l₂ c).imp (fun e => ⟨.fastSign c ts m (first _ v), ⟨e, u.1, u.2.1, (first_length ..).le⟩, nofun, by rw [Call.act, vector_first u.2.2]⟩) fun e =>
      ⟨.quiet, by simp only [Stand.answer, Stand.move, State.openFour, e]; exact congrArg (fun l => Prog.ret (_, { z with opened := l })) (List.append_nil _)⟩
  · obtain ⟨⟨w, a, rfl⟩, b⟩ := u
    exact (far l₂ c).imp (fun e => ⟨.fastNext c w (first _ v), ⟨e, a, (first_length ..).le⟩, nofun, by rw [Call.act, vector_first b]⟩) fun e =>
      ⟨.quiet, by simp only [Stand.answer, Stand.move, State.answer, e]; rfl⟩
  · exact .inl ⟨.fall j, trivial, nofun, rfl⟩
theorem near_path (hG : Given G D x pre) {xs z'} (p : Path g z xs z') : ∀ {n}, Front.Reached B n z → n + xs.length ≤ 2 ^ 256 → (∀ a ∈ xs, Near B a) →
    ∃ (zs : List (Call G)) (m : ℕ), (∀ y ∈ zs, y.Tidy B) ∧ Path g z (zs.map Call.act) z' ∧ Front.Reached B m z' ∧ m ≤ n + xs.length := by
  induction p with
  | nil z => exact fun h _ _ => ⟨[], _, nofun, .nil z, h, le_rfl⟩
  | cons a z r y xs z' m _ ih =>
    intro n h hn u
    rw [List.length_cons] at hn ⊢
    obtain ⟨c, t, o, rfl⟩ | ⟨r', e⟩ := near_step hG h (by omega) (u a List.mem_cons_self)
    · have := Bool.toNat_le (!c.isOra)
      obtain ⟨zs, k, t', p, h', l⟩ := ih (.step c (r, y) h t ⟨g, m⟩) (by omega) fun b v => u b (List.mem_cons_of_mem _ v)
      exact ⟨c :: zs, k, List.forall_mem_cons.2 ⟨t, t'⟩, .cons _ _ r y _ _ m p, h', by omega⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 (e ▸ m))
      exact (ih h (by omega) fun b v => u b (List.mem_cons_of_mem _ v)).imp fun _ => .imp fun _ v => ⟨v.1, v.2.1, v.2.2.1, by have := v.2.2.2; omega⟩
theorem cast_mono {B' : ℕ} (h : B ≤ B') {c : Cast G} : c.Tidy B → c.Tidy B' := fun ⟨b, c, d, e, f, g, i, j, k, l⟩ => ⟨b, c, d, e, f, g, i, j, k.trans h, l.trans h⟩
theorem near_told (hG : G.Fit) (hn : G.n ≤ 256) (hR : G.maxRuns ≤ 2 ^ 256) (hB : 2 ≤ B) {y : MoulinHelped.Move (G.static ∅)} (h : MoulinHelped.Fast.Witness.Told y) :
    Near B (.move y.up) := by
  cases h with
  | start j e => exact (up_receivers _).trans e
  | early T δ c n j ok hr =>
    obtain ⟨w, o, u, e⟩ := early_written hn hG ((up_ok _).2 ok) T δ (hr n).1 (hr n).2.1 (fun i => by
      have := (hr n).2.2 i
      revert this; rcases MoulinHelped.Broadcast.nonces _ i with k | k
      exacts [fun v => lt_of_lt_of_le v hR, fun v => v.trans_lt (Nat.two_pow_pos _)]) j
    exact ⟨w, o, ⟨cast_mono hB u.1, u.2⟩, e⟩
  | @late _ own _ g S c n j ok ho hq =>
    obtain ⟨w, o, u, e⟩ := late_written hn hG ((up_ok _).2 ok) g S (own := own) (fun i => by
      obtain ⟨_, _, _, i', s, v, p, e, q⟩ := ho rfl i
      have := outs_padded hG ((up_ok _).2 ok) e i' p s
      obtain q | q := q <;> rw [q]
      · exact this
      · convert this.update (x := .key) (past_cut (m := (2944, 1280)) v (by norm_num) (by norm_num)) using 1
        funext x; cases x <;> simp [upShares, Output.down]) hq n j
    exact ⟨w, o, ⟨cast_mono hB u.1, u.2⟩, e⟩
end MoulinHelped.Adaptive.Counted.Witness
