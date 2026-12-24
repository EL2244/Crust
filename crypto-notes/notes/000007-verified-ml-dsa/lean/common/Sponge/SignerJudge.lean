import Sponge.Spend
import Signer.JoinCode
/-! The calls of the permutation that the test of the game needs. -/
namespace MlDsa.Sponge
open Skel
open Problems (Y)
variable {α β : Type} {O : XQ → Y} {l : List XQ} {n m N N' : Nat} {P : α → Prop} {Q : β → Prop} {T : Orc α}

/-- From n calls to N, where the chunks of l are paid. -/
def Beyond (O : XQ → Y) (l : List XQ) (P : α → Prop) (T : Orc α) (n N : Nat) : Prop :=
  ∀ u, Covered (u ++ l) n → Spends Short O P T (u ++ l) N
theorem Beyond.of (h : Spends Short O P T [] m) : Beyond O l P T n (m + n) := fun _ c => h.grow c
theorem Beyond.ret {a : α} (h : P a) (hn : n ≤ N) : Beyond O l P (.ret a) n N := fun _ c => ⟨Covered.le c hn, h⟩
theorem Beyond.bind {f : α → Orc β} (h : Beyond O l P T n N) (hf : ∀ a, P a → Beyond O l Q (f a) N N') :
    Beyond O l Q (T.bind f) n N' := fun u c => by
  have k := h u c
  clear h c
  induction T generalizing u with
  | ret a => exact hf a k.2 u k.1
  | ask p g ih => exact ⟨k.1, ih _ (p :: u) k.2⟩
  | coin d g ih => exact fun b hb => ih b u (k b hb)
theorem Beyond.free {d x} (hx : IsBytes x) (h : (d, x, 0) ∈ l) (hd : d ≠ .shake128 := by decide) : Beyond O l (· = Lang.stream O d x 64) (hash d x 64) n n := fun u c => by
  refine Spends.gives (P := fun _ => True) (Lang.hash_gives O d x 64) ?_ rfl
  rw [Orc.hash_64]
  exact ⟨⟨hx, fun e => absurd e hd⟩, c.sub fun p hp => (List.mem_cons.1 hp).elim (· ▸ List.mem_append_right _ h) id, trivial⟩
theorem Beyond.spends (h : Beyond O l P T n N) (c : Covered l n) : Spends Short O P T [] N :=
  (h [] c).imp fun _ u k p => ⟨k.sub fun q hq => List.mem_append_left _ (by simpa using hq), p⟩
theorem isBytes_append {a b : Bytes} (h : IsBytes a) (h' : IsBytes b) : IsBytes (a ++ b) := fun x hx =>
  (List.mem_append.1 hx).elim (h x) (h' x)
theorem isBytes_take {a : Bytes} (h : IsBytes a) (k : Nat) : IsBytes (a.take k) := fun x hx => h x (List.mem_of_mem_take hx)
end MlDsa.Sponge

namespace MlDsa.Signer.Join
open Skel Sponge Spec
open Cover (Rets rets_bind)
variable {O : XQ → Problems.Y}
attribute [local irreducible] MlDsa.hash

theorem expandA_spends {ρ : Bytes} (h : IsBytes ρ) (hl : ρ.length ≤ 32) : Spends Short O (fun _ => True) (Fips.expandA ρ) [] 400 := Fips.expandA_eq ρ ▸
  (Spends.mapM_le (Q := fun _ => True) (c := 7) _ fun n hn =>
    (spends_short O .shake128 (len := 34) (isBytes_append h fun b hb => by
      have := List.mem_range.1 hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega) 1008 (by simp; omega) fun _ => by decide).bind (m := 0)
      fun _ _ => .ret trivial 0).mono (by decide) fun _ _ => trivial
theorem ball_spends {ct : Bytes} (h : IsBytes ct) (hl : ct.length ≤ 64) : Spends Short O (fun _ => True) (Fips.sampleInBall ct) [] 3 :=
  ((spends_short O .shake256 h _ hl nofun).bind (Q := fun _ => True) (m := 0) fun _ _ => .ret trivial 0).mono (by decide) fun _ _ => trivial
theorem w1_bytes (w : Nat → Nat → Int) : IsBytes (Sig.Encode.w1Encode w) ∧ (Sig.Encode.w1Encode w).length ≤ 1024 :=
  ⟨Sig.Encode.w1Encode_lt w, by rw [Sig.Encode.length_w1Encode] <;> decide⟩

variable {pk M σ : Bytes} {l : List XQ} {n : Nat}
theorem verify_beyond (h : IsBytes pk ∧ IsBytes M ∧ IsBytes σ) (h1 : (.shake256, pk, 0) ∈ l)
    (h2 : (.shake256, Lang.stream O .shake256 pk 64 ++ M, 0) ∈ l) : Beyond O l (fun _ => True) (Fips.verify pk M σ) n (9 + (3 + (400 + n))) := by
  have tr : IsBytes (Lang.stream O .shake256 pk 64 ++ M) := isBytes_append (Lang.stream_lt _ _ _ _) h.2.1
  rw [Orc.verify_eq]
  split
  · exact .ret trivial (by omega)
  split
  case h_1 => exact .ret trivial (by omega)
  refine (Beyond.of (expandA_spends (OnLists.nats_lt _) (by simp [Fips.rho]))).bind fun A _ => (Beyond.free h.1 h1).bind fun _ e => ?_
  subst e
  refine (Beyond.free tr h2).bind fun _ e => ?_
  subst e
  refine (Beyond.of (ball_spends (OnLists.sigC_lt _) (by rw [Sig.Encode.length_sigC] <;> decide))).bind fun c _ => ?_
  split
  · exact .ret trivial (by omega)
  · refine (Beyond.of ((spends_short O .shake256 (len := 64 + 1024) (isBytes_append (Lang.stream_lt _ _ _ _) (w1_bytes _).1) _ ?_ nofun).mono
      (m := 9) (by decide) fun _ _ => trivial)).bind fun _ _ => .ret trivial (Nat.le_refl _)
    rw [List.length_append, Lang.length_stream]
    exact Nat.add_le_add_left (w1_bytes _).2 _

/-- Public keys are bytes, and not long. -/
def PkOk (k : Bytes × Bytes) : Prop := k.1.length ≤ 2592 ∧ IsBytes k.1
attribute [local irreducible] Fips.verify
theorem won_spends (s : Bool) (o : Forgery) {w : World} (hw : ∀ k ∈ w.keys, PkOk k) {m : Nat} (hm : o.2.1.length ≤ m) :
    Spends Short O (fun _ => True) (won s o w) [] (500 + m / 136) := by
  have hk : PkOk (w.keys.getD o.1 ([], [])) := by
    rw [List.getD_eq_getElem?_getD]
    cases e : w.keys[o.1]? with
    | none => exact ⟨Nat.zero_le _, IsBytes.nil⟩
    | some k => exact hw k (List.mem_of_getElem? e)
  unfold PkOk at hk
  unfold won
  dsimp only
  generalize (w.keys.getD o.1 ([], [])).1 = pk at hk ⊢
  have tr : IsBytes (Lang.stream O .shake256 pk 64 ++ o.2.1.nat) := isBytes_append (Lang.stream_lt _ _ _ _) (IsBytes.nat _)
  refine Beyond.spends (l := [(.shake256, pk, 0)] ++ [(.shake256, Lang.stream O .shake256 pk 64 ++ o.2.1.nat, 0)]) (n := 20 + (2 + m / 136))
    ((Beyond.free hk.2 (by simp)).bind fun _ e => ?_) ?_
  · subst e
    refine (Beyond.free tr (by simp)).bind fun μ _ => ?_
    split
    · exact .ret trivial (by omega)
    split
    · exact .ret trivial (by omega)
    · exact (verify_beyond ⟨hk.2, IsBytes.nat _, IsBytes.nat _⟩ (by simp) (by simp)).bind fun _ _ => .ret trivial (by omega)
  · refine Covered.append (Covered.le (Covered.one (d := .shake256) (x := pk) (j := 0) (by simp)) ?_)
      (Covered.le (Covered.one (d := .shake256) (x := Lang.stream O .shake256 pk 64 ++ o.2.1.nat) (j := 0) (by simp)) ?_)
    · rw [calls_eq]; have := hk.1; simp only [rate, reduceCtorEq, if_false]; omega
    · rw [calls_eq, List.length_append, Lang.length_stream, Octets.nat, List.length_map]; simp only [rate, reduceCtorEq, if_false]; omega
theorem keygen_pk (ξ : Bytes) : Rets (fun l => PkOk (reply l)) (keygen ξ) := by
  refine (hash_rets ..).bind fun x hx => rets_bind _ fun A => rets_bind _ fun ss => ?_
  have e : (Ev.reveal (x.take 32) :: ss.map fun s => .reveal (pattern s) : Events) = (x.take 32 :: ss.map pattern).map .reveal := by
    simp
  dsimp only
  rw [e]
  split
  · show PkOk (reply _)
    rw [reply_append]; exact ⟨Nat.zero_le _, IsBytes.nil⟩
  · refine rets_bind _ fun tr => ?_
    show PkOk (reply _)
    rw [reply_append]
    refine ⟨?_, Sig.Codec.pkEncode_lt _ _⟩
    show (Sig.Codec.pkEncode _ _).length ≤ _
    rw [Sig.Codec.length_pkEncode] <;> decide
end MlDsa.Signer.Join
