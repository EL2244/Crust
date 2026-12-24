import Refine.MoulinHelpedSealed.Proof.Plan
import Refine.MoulinHelped.Proof.Eval
/-! # The values of points at fixed tables -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Moulin.Engine (nth)
namespace Fixed
variable (F : Fixed G V)
/-- The party is in the committee. -/
abbrev In (j : Party G) : Prop := j ∈ G.members F.N.home
theorem hashOf_fn (w parts) : F.X.hashOf w parts = F.X.fn (hashIn w parts) := rfl
theorem prfOf_fn (k : Dig) (w parts) : F.X.prfOf (List.ofFn k) w parts = F.X.fn (prfIn k w parts) := rfl
theorem gOf_fn {w} (h : label w ≠ label "tie") (parts) : F.X.gOf w parts = F.X.fn (xofIn w parts) := dif_neg fun u => h u.1
theorem ofFn_first (n : ℕ) (s : MoulinHelped.Stream) : List.ofFn (HelpedLayer.first n s) = s.read 0 n :=
  List.ext_getElem (by simp [Stream.read]) fun k _ _ => by simp [Stream.read, HelpedLayer.first]
theorem ofFn_read (n a : ℕ) (s : MoulinHelped.Stream) : List.ofFn (fun k : Fin n => nth s (a + k)) = s.read a n :=
  List.ext_getElem (by simp [Stream.read]) fun k _ _ => by simp [Stream.read]
theorem nth_self {n : ℕ} (s : Fin n → Fin 256) : (fun k : Fin n => nth s k) = s := funext fun k => dif_pos k.2
theorem names {l : List (Party G)} {y : List Bytes} (h : ∀ j ∈ l, F.In j) (h' : ∀ p ∈ y, p.length < 2 ^ 64)
    (hy : y.length < 2 ^ 64 := by simp) : F.N.Names l y := ⟨h, hy, h'⟩
theorem point_of {x : Point G} {f} (h : F.N.input x = some f) : F.point x = x.cut (bytesOf f (F.X.fn f)) := by
  have e : F.N.value x = (F.N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f := by
    rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h
  rw [point, e, h]; rfl
theorem point_if (x : Point G) {c : Prop} {d : Decidable c} {f} (e : F.N.input x = if c then some f else none) (h : c) :
    F.point x = x.cut (bytesOf f (F.X.fn f)) := F.point_of (e.trans (if_pos h))
variable {F} {a b j : Party G}
theorem point_rid {parts row} (h : ∀ p ∈ parts, p.length < 2 ^ 64) (hs : parts.getLast? = some (text "sealed"))
    (hn : parts.length + row.length < 2 ^ 64) :
    F.point (.hash (.rid parts row)) = F.X.hashOf "rid" (parts ++ row.map List.ofFn) :=
  (F.point_if (.hash (.rid parts row)) rfl ⟨F.names nofun (fun p m => (List.mem_append.1 m).elim (h p) fun m => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp) (by simpa using hn), hs⟩).trans (nth_self _)
theorem point_view {th c row} (h : c.length < 2 ^ 64) (h' : row.length < 2 ^ 32) :
    F.point (.hash (.view th c row)) = F.X.hashOf "view" [List.ofFn th, c, row.flatMap List.ofFn] := by
  refine (F.point_if (.hash (.view th c row)) rfl (F.names nofun fun p m => ?_)).trans (nth_self _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact h
  · have : (row.flatMap List.ofFn).length = 64 * row.length := by
      clear h'; induction row with
      | nil => rfl
      | cons x l ih => simp only [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons]; omega
    omega
theorem point_next {th} {c : Bytes} (h : c.length < 2 ^ 64) : F.point (.hash (.next th (c.map (·.val)))) = F.X.hashOf "view" [List.ofFn th, c] := by
  have e : (c.map (·.val)).map (Fin.ofNat 256) = c := by simp [List.map_map, Function.comp_def]
  refine (F.point_of (f := hashIn "view" [List.ofFn th, c]) ?_).trans (nth_self _)
  simp only [Setting.input, e]
  exact if_pos ⟨(F.names nofun (by simpa using h)), fun n m => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; exact x.2⟩
theorem point_opening {th fast ts} {msg : Bytes} (h : msg.length < 2 ^ 64) (h₁ : ts.length < 256) (h₂ : ∀ τ ∈ ts, τ < 256) :
    F.point (.hash (.opening th fast ts msg)) = F.X.hashOf "sign" [List.ofFn th, counted ts, msg, [if fast then 1 else 2]] :=
  (F.point_if (.hash (.opening th fast ts msg)) rfl ⟨(F.names nofun (by simpa using h)), h₁, h₂⟩).trans (nth_self _)
theorem point_deposit {rid} {y : Bytes} (h : y.length < 2 ^ 64) : F.point (.hash (.deposit rid y)) = F.X.hashOf "mask" [List.ofFn rid, y] :=
  (F.point_if (.hash (.deposit rid y)) rfl (F.names nofun (by simpa using h))).trans (nth_self _)
theorem point_context {v} {z : Told} (h : z.facts.length < 2 ^ 64) (h' : z.common.length < 2 ^ 64) (hc : z.live = z.count) :
    F.point (.hash (.context v z)) = F.X.hashOf "mask" [List.ofFn v, z.facts, z.common] :=
  (F.point_if (.hash (.context v z)) rfl ⟨F.names nofun (by simpa using And.intro h h'), hc⟩).trans (nth_self _)
theorem point_part {y : Bytes} (h : y.length < 2 ^ 64) : F.point (.hash (.part y)) = HelpedLayer.first 64 (F.X.gOf "private" [y]) := by
  rw [F.gOf_fn (by decide)]; exact F.point_if (.hash (.part y)) rfl (F.names nofun (by simpa using h))
theorem two (ha : F.In a) (hb : F.In b) : ∀ j ∈ [a, b], F.In j := by simp [ha, hb]
theorem one (ha : F.In a) : ∀ j ∈ [a], F.In j := by simp [ha]
theorem point_run {k rid} (ha : F.In a) (hb : F.In b) :
    F.point (.keyed k (.run rid (a, b))) = HelpedLayer.first 64 (F.X.prfOf (List.ofFn k) "run" [List.ofFn rid, Sealed.OnBytes.part a, Sealed.OnBytes.part b]) :=
  F.point_if (.keyed k (.run rid (a, b))) rfl (F.names (two ha hb) nofun)
theorem point_echo {k th} {w x : Bytes} (ha : F.In a) (hb : F.In b) (h : w.length < 2 ^ 64) (h' : x.length < 2 ^ 64) :
    F.point (.keyed k (.echo a b th (.inl (w, x)))) =
      HelpedLayer.first 32 (F.X.prfOf (List.ofFn k) "echo" [w, Sealed.OnBytes.part a, Sealed.OnBytes.part b, List.ofFn th, x]) :=
  F.point_if (.keyed k (.echo a b th (.inl (w, x)))) rfl (F.names (two ha hb) (by simpa using And.intro h h'))
theorem point_mark {k l v} (ha : F.In a) (hb : F.In b) :
    F.point (.keyed k (.mark l a b v)) = HelpedLayer.first 48 (F.X.prfOf (List.ofFn k) l.tag [num a, num b, List.ofFn v]) :=
  F.point_if (.keyed k (.mark l a b v)) rfl (F.names (two ha hb) nofun)
theorem point_draw {hedge seed} {p k : ℕ} (hp : p < 2 ^ 64) (hk : k < 256) : F.point (.draw hedge (p + 2 ^ 64 * k, seed)) =
    HelpedLayer.first 64 (F.X.prfOf (List.ofFn hedge) "sealed draw" [[.ofNat 256 k, 0], le 8 p, List.ofFn seed]) := by
  refine F.point_of (f := prfIn hedge "sealed draw" [[.ofNat 256 k, 0], le 8 p, List.ofFn seed]) ?_
  simp only [Setting.input]
  rw [if_pos (by omega), show (p + 2 ^ 64 * k) / 2 ^ 64 = k by omega, show (p + 2 ^ 64 * k) % 2 ^ 64 = p by omega]
theorem point_nonce {dr p} (ha : F.In a) (hp : p < 2 ^ 64) :
    F.point (.nonce dr a p) = HelpedLayer.first 64 (F.X.prfOf (List.ofFn dr) "sealed nonce" [F.N.key a, le 8 p]) := F.point_if (.nonce dr a p) rfl ⟨(F.names (one ha) nofun), hp⟩
theorem point_secret {dr p} (ha : F.In a) (hp : p < 2 ^ 64) :
    F.point (.secret dr a p) = HelpedLayer.first 64 (F.X.prfOf (List.ofFn dr) "sealed secret" [F.N.key a, le 8 p]) := F.point_if (.secret dr a p) rfl ⟨(F.names (one ha) nofun), hp⟩
theorem point_seeds {sv th} (ha : F.In a) :
    F.point (.seeds sv th a) = fun (c : Fin 64) (k : Fin 64) => nth (F.X.prfOf (List.ofFn sv) "sealed seed" [List.ofFn th, num a]) (64 * c + k) :=
  F.point_if (.seeds sv th a) rfl (F.names (one ha) nofun)
/-- Seed c as bytes. -/
theorem seeds_read {sv th} (ha : F.In a) (c : Fin 64) :
    List.ofFn (F.point (.seeds sv th a) c) = (F.X.prfOf (List.ofFn sv) "sealed seed" [List.ofFn th, num a]).read (64 * c) 64 := by
  rw [point_seeds ha]; exact ofFn_read 64 _ _
theorem point_bindKey {rk rid} (ha : F.In a) (hb : F.In b) :
    F.point (.bindKey rk rid (a, b)) = HelpedLayer.first 192 (F.X.gOf "key" [List.ofFn rk, List.ofFn rid, num a, num b]) := by
  rw [F.gOf_fn (by decide)]; exact F.point_if (.bindKey rk rid (a, b)) rfl (F.names (two ha hb) nofun)
theorem point_bindSeed {seed nonce c} (ha : F.In a) :
    F.point (.bindSeed seed nonce a c) = HelpedLayer.first 192 (F.X.gOf "seed" [List.ofFn seed, List.ofFn nonce, num a, le 2 c]) := by
  rw [F.gOf_fn (by decide)]; exact F.point_if (.bindSeed seed nonce a c) rfl (F.names (one ha) nofun)
theorem point_markHash {v y} (ha : F.In a) (hb : F.In b) :
    F.point (.markHash v a b y) = HelpedLayer.first 64 (F.X.gOf "sealed tag hash" [List.ofFn v, num a, num b, List.ofFn y]) := by
  rw [F.gOf_fn (by decide)]; exact F.point_if (.markHash v a b y) rfl (F.names (two ha hb) nofun)
theorem point_cover {l sum v} (ha : F.In a) : F.point (.cover l sum v a) = F.X.gOf l.stream [List.ofFn sum, List.ofFn v, num a] := by
  rw [F.gOf_fn (by cases l <;> decide)]; exact (F.point_if (.cover l sum v a) rfl (F.names (one ha) nofun)).trans (nth_self _)
theorem point_audit {rid} {word : Bytes} (h : word.length < 2 ^ 64) : F.point (.audit rid word) = F.X.gOf "audit" [List.ofFn rid, word] := by
  rw [F.gOf_fn (by decide)]; exact (F.point_if (.audit rid word) rfl (F.names nofun (by simpa using h))).trans (nth_self _)
theorem point_dither {seed rid salt c} (ha : F.In a) : F.point (.dither seed rid salt a c) =
    fun j : Fin 8 => F.X.gOf "dither" [List.ofFn seed, List.ofFn rid, List.ofFn salt, num a, le 2 c, le 2 j] := by
  rw [point, Setting.value, if_pos (F.names (y := []) (one ha) nofun)]
  refine (Hop.eval_each (α := MoulinHelped.Stream) F.octet _).trans ?_
  funext j; rw [F.gOf_fn (by decide)]; rfl
theorem eval_mapM {Z β γ : Type} {W : Z → Type} (g : (z : Z) → W z) (f : β → Prog Z W γ) (l : List β) :
    Hop.eval g (l.mapM f) = l.map fun a => Hop.eval g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Hop.eval_bind, ih, Hop.eval_pure, List.map_cons]
/-- The draws of the stream from a to b for the use u, if it has an input. -/
def drawnAt (F : Fixed G V) (rk : Dig) (a b : Party G) (u : Use) (h : Bool) : Option MoulinHelped.Drawn :=
  (StreamId.input (u, h, .ofNat _ (G.point a), .ofNat _ (G.point b))).map fun y n => (F.X.gOf y.1 (List.ofFn rk :: y.2)).draw (modulus h) n
theorem input_label {x : StreamId} {y} (e : x.input = some y) : label y.1 ≠ label "tie" := by
  obtain ⟨u, h, i, j⟩ := x
  rcases u with _ | _ | _ | _ | _ <;> cases h <;> simp only [StreamId.input, Option.some.injEq, reduceCtorEq] at e <;> subst e <;> dsimp only <;> decide
theorem point_streams {rk} (ha : F.In a) (hb : F.In b) (u n) : F.point (.streams rk a b) u n =
    ((F.drawnAt rk a b u false).elim (F.e (.streams rk a b) u n).1 fun d => (d n : Moulin.Fp),
      (F.drawnAt rk a b u true).elim (F.e (.streams rk a b) u n).2 fun d => (d n : Fq)) := by
  have one' (u h) : Hop.eval F.octet ((streamIn rk a b u h).elim (pure none) fun f =>
      (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f : Octets G (Option MoulinHelped.Drawn)) = F.drawnAt rk a b u h := by
    have k (w y) (hw : label w ≠ label "tie") : Hop.eval F.octet ((fun y' => some fun n : Fin (2 ^ 21) =>
        Stream.draw (fun k => bytesOf (xofIn w y) y' k) (modulus h) n) <$> (fn (xofIn w y) : Octets G _)) = some fun n : Fin (2 ^ 21) => (F.X.gOf w y).draw (modulus h) n := by
      rw [Hop.eval_map, F.gOf_fn hw]; exact congrArg (fun s : MoulinHelped.Stream => some fun n : Fin (2 ^ 21) => s.draw (modulus h) n) (nth_self _)
    unfold streamIn drawnAt
    cases e : StreamId.input (u, h, .ofNat _ (G.point a), .ofNat _ (G.point b)) with
    | none => rfl
    | some y => exact k _ _ (input_label e)
  have hu : u ∈ uses := by simp [uses]
  rw [point, Setting.value, if_pos (F.names (y := []) (two ha hb) nofun)]
  simp only [Hop.eval_bind, eval_mapM, Hop.eval_pure, seq_eq_bind_map, Hop.eval_map, one']
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
  rfl
/-- A pad of a pair: draws from two streams under the pair key. -/
theorem point_pad {k v} (ha : F.In a) (hb : F.In b) : F.point (.keyed k (.pad v (a, b))) = fun n : Fin (2 ^ 21) =>
    let one (h : Bool) := (F.X.prfOf (List.ofFn k) "pad" [List.ofFn v, Sealed.OnBytes.part a, Sealed.OnBytes.part b, le 8 (modulus h)]).draw (modulus h) n
    ((one false : Moulin.Fp), (one true : Fq)) := by
  rw [point, Setting.value, if_pos (F.names (y := []) (two ha hb) nofun)]; rfl
end Fixed
end Refine.MoulinHelpedSealed
