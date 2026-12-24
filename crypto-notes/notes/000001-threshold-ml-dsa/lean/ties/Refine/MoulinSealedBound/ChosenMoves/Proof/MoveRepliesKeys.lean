import Refine.MoulinSealedBound.ChosenMoves.Proof.MoveRepliesOuter
/-! # Resharing: names, keys and streams after the first reply -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Moulin.ShutKey (keyAfter greeting)
open Refine.Moulin.ShutMove (InnerAt Shown listedKey)
open Refine.Moulin.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock afterCoin afterRows dealing locking coining rowing moved storing' afterStore)
open MoulinMajority.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinMajority.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinMajority.Sessions (Memory Mac pairOf)
open MoulinMajority.Sealed.Core (sendP)
open Refine.MoulinSealed (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
open Rounds
open Refine.MoulinSealedBound.Keys (handedIn xor_bytes)
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {p : Refine.Moulin.Reshare.Fixed G} {a : Held G} {H : Here G} {β : Type} {i j : Party G}
theorem lookup_one {A B : Type} [BEq A] [LawfulBEq A] {y : A} {k : B} : ∀ {l : List (A × B)}, (y, k) ∈ l → (∀ u ∈ l, u.1 = y → u.2 = k) → l.lookup y = some k
  | (u₁, u₂) :: l, m, h => by
    by_cases e : y = u₁
    · subst e; rw [List.lookup_cons, beq_self_eq_true]; exact congrArg some (h (y, u₂) (by simp) rfl)
    · rw [List.lookup_cons, beq_false_of_ne e]
      exact lookup_one ((List.mem_cons.1 m).resolve_left fun v => e (congrArg Prod.fst v)) fun u v => h u (by simp [v])
theorem proper_ne {h R} (pr : Proper h R i j) (ne : i ≠ j) : number R i ≠ number R j := by
  rcases pr with ⟨-, u, v⟩ | ⟨-, -, v, -⟩
  · have := v.resolve_right ne
    unfold number
    by_cases c : i ∈ R
    · rw [if_pos c, if_pos (u.1 c)]; omega
    · rw [if_neg c, if_neg fun w => c (u.2 w)]; omega
  · exact v
/-- A party of the run is old or new. -/
theorem sides (ok : p.t.Ok) (h : j ∈ everyone p.t) : j ∈ p.S ∧ G.committee j = p.key.committee ∧ j ∉ p.t.receivers ∨ j ∉ p.S ∧ G.committee j = p.ρ ∧ j ∈ p.t.receivers := by
  have old (u : j ∈ p.S) : G.committee j = p.key.committee := (mem_filter.1 (ok.1 u)).2
  rcases mem_union.1 h with u | u
  · exact .inl ⟨u, old u, fun v => ok.2.2.2.1 ((mem_filter.1 v).2.symm.trans (old u))⟩
  · exact .inr ⟨fun v => ok.2.2.2.1 ((mem_filter.1 u).2.symm.trans (old v)), (mem_filter.1 u).2, u⟩
theorem mates_iff (ok : p.t.Ok) (hi : i ∈ everyone p.t) : j ∈ mates i p.t ↔ j ∈ greeted p.t i := by
  have nd : (partyList p.t).Nodup := List.Nodup.append (sort_nodup _ _) (sort_nodup _ _) fun x u v =>
    ((sides ok (mem_union_left _ (Refine.Moulin.mem_olds.1 u))).elim (·.2.2 (Refine.Moulin.mem_news.1 v)) (·.1 (Refine.Moulin.mem_olds.1 u)))
  simp only [mates, greeted]
  rcases sides ok hi with ⟨u, -, v⟩ | ⟨u, -, v⟩
  · rw [if_neg v, if_pos (show i ∈ p.t.parties from u), Refine.Moulin.mem_news]
  · rw [if_pos v, if_neg (show i ∉ p.t.parties from u), nd.mem_erase_iff, mem_erase, all_mem]; rfl
theorem mates_sub (h : j ∈ mates i p.t) : j ∈ everyone p.t ∧ j ≠ i := by
  simp only [mates] at h
  split at h
  · exact ⟨mem_of_mem_erase h, ne_of_mem_erase h⟩
  · next c => exact ⟨mem_union_right _ h, fun e => c (e ▸ h)⟩
theorem not_mate (ok : p.t.Ok) (hi : i ∈ everyone p.t) (hj : j ∈ everyone p.t) (ne : j ≠ i) (h : j ∉ mates i p.t) : i ∈ p.S ∧ j ∈ p.S := by
  simp only [mates] at h
  split at h
  · exact (h (mem_erase.2 ⟨ne, hj⟩)).elim
  · next c => exact ⟨((sides ok hi).resolve_right fun u => c u.2.2).1, ((sides ok hj).resolve_right fun u => h u.2.2).1⟩
/-- The name of the run, the wallet that notes it, and the names after the first reply. -/
def madeOf (M : Machine G) (a : Held G) : Sealed.OnBytes.ChosenMoves.Made := ⟨(List.ofFn (M.X.hashOf "task" a.proc.parts)).drop 2, 0, a.proc.t.committee, target a.proc.t⟩
def noting (M : Machine G) (b : Wallet G) (a : Held G) : Wallet G := { b with tops := b.tops ++ [(madeOf M a, (List.ofFn (M.X.hashOf "task" a.proc.parts)).take 2)] }
def sealedTo (M : Machine G) (a : Held G) (j : Party G) : Ct × Sealed.OnBytes.ChosenMoves.Short := M.W.sealed (Sealed.OnBytes.ChosenMoves.listing a.proc.t a.about j) j (a.sent j)
def nameTo (M : Machine G) (a : Held G) (j : Party G) : Sealed.OnBytes.ChosenMoves.Made := { madeOf M a with own := (sealedTo M a j).2 }
theorem sealed_honest (h : j ∉ G.corrupt) : sealedTo M a j = (a.sent j, 0) := if_neg h
theorem name_honest (h : j ∉ G.corrupt) : nameTo M a j = madeOf M a := by rw [nameTo, sealed_honest h]; rfl
def ringAfter (M : Machine G) (a : Held G) (cts : Party G → Ct) : Ring G :=
  ⟨fun j => if j ∈ mates M.i a.proc.t then some (if M.i < j then (nameTo M a j, (sealedTo M a j).1, cts j) else (nameTo M a j, cts j, (sealedTo M a j).1)) else a.ring j, a.ring.new⟩
def greetedBy (M : Machine G) (a : Held G) (cts : Party G → Ct) (rid th : Dig) : Held G :=
  { a with proc := { a.proc with rid := rid, first := th, th := th }, ring := ringAfter M a cts }
theorem paired_after (hG : G.Ok) (st : Standing M b p a H) (cts rid th) : Paired M (greetedBy M a cts rid th) := fun j hj ne => by
  have tp := st.task
  show Proper (ringAfter M a cts j) a.proc.t.receivers M.i j ∧ Proper (ringAfter M a cts j) a.proc.t.receivers j M.i
  have hj : j ∈ everyone p.t := tp ▸ hj
  have same {x y : Party G} (e : G.committee x = G.committee y) (u : x ∈ p.t.receivers ↔ y ∈ p.t.receivers) (v : x ≠ y) (h) : Proper h p.t.receivers x y :=
    .inl ⟨e, u, .inl fun w => v ((hG.2 (G.committee y)).1.injOn (mem_filter.2 ⟨mem_univ _, e⟩) (mem_filter.2 ⟨mem_univ _, rfl⟩) w)⟩
  have cross {x y : Party G} (o : G.committee x = p.key.committee ∧ x ∉ p.t.receivers) (n : G.committee y = p.ρ ∧ y ∈ p.t.receivers) {h : Option (Handle G)}
      (e : ∃ z ∈ h, z.1.new = p.ρ) : Proper h p.t.receivers x y ∧ Proper h p.t.receivers y x := by
    have d : G.committee x ≠ G.committee y := fun w => st.ok.2.2.2.1 (n.1.symm.trans (w.symm.trans o.1))
    have nn : number p.t.receivers x ≠ number p.t.receivers y := by have := hG.1 x; have := hG.1 y; unfold number; rw [if_neg o.2, if_pos n.2]; omega
    obtain ⟨z, hz, ez⟩ := e
    have u : x ∈ p.t.receivers ↔ G.committee x = z.1.new := iff_of_false o.2 fun w => d (w.trans (ez.trans n.1.symm))
    have v : y ∈ p.t.receivers ↔ G.committee y = z.1.new := iff_of_true n.2 (n.1.trans ez.symm)
    exact ⟨.inr ⟨d, iff_of_false o.2 (not_not.2 n.2), nn, z, hz, u, v⟩, .inr ⟨d.symm, iff_of_true n.2 o.2, nn.symm, z, hz, v, u⟩⟩
  have named (u : ¬ (M.i ∈ p.S ∧ j ∈ p.S)) : ∃ z ∈ ringAfter M a cts j, z.1.new = p.ρ := by
    have m : j ∈ mates M.i a.proc.t := by rw [tp]; exact by_contra fun v => u (not_mate st.ok st.member hj ne v)
    refine ⟨_, if_pos m, ?_⟩
    split <;> (show target a.proc.t = _; rw [tp]; rfl)
  rw [tp]
  rcases sides st.ok st.member with u | u <;> rcases sides st.ok hj with v | v
  · exact ⟨same (u.2.1.trans v.2.1.symm) (iff_of_false u.2.2 v.2.2) ne.symm _, same (v.2.1.trans u.2.1.symm) (iff_of_false v.2.2 u.2.2) ne _⟩
  · exact cross u.2 v.2 (named fun w => v.1 w.2)
  · exact (cross v.2 u.2 (named fun w => u.1 w.1)).symm
  · exact ⟨same (u.2.1.trans v.2.1.symm) (iff_of_true u.2.2 v.2.2) ne.symm _, same (v.2.1.trans u.2.1.symm) (iff_of_true v.2.2 u.2.2) ne _⟩
theorem grows_noting : Grows b (noting M b a) := ⟨rfl, List.prefix_rfl, List.prefix_append ..⟩
theorem top_noted (o : Once (noting M b a)) : (noting M b a).tops.lookup (madeOf M a) = some ((List.ofFn (M.X.hashOf "task" a.proc.parts)).take 2) :=
  have m : (madeOf M a, (List.ofFn (M.X.hashOf "task" a.proc.parts)).take 2) ∈ (noting M b a).tops := List.mem_append_right _ (List.mem_singleton_self _)
  lookup_one m fun u v e => o.2 u v _ m e
/-- The key toward a party that was greeted. -/
theorem key_after (st : Standing M b p a H) (k : M.Keeps b) (o : Once (noting M b a)) {cts : Party G → Ct} (mt : j ∈ mates M.i a.proc.t)
    (nn : number a.proc.t.receivers M.i ≠ number a.proc.t.receivers j) {H₀ : Here G} (tk : H₀.l.task = a.proc.t) (pt : H₀.l.party = M.i) (ps : H₀.l.parts = a.proc.parts)
    (s : M.Made b (Sealed.OnBytes.ChosenMoves.listing a.proc.t a.about j) j (a.sent j) (H₀.sent j)) :
    H₀.pairKeyAt M.X (M.seeds M.i) j (List.ofFn (cts j)) = List.ofFn (M.keyAt (noting M b a) j (ringAfter M a cts j)) := by
  have tp := st.task
  obtain ⟨hj, ne⟩ := mates_sub (p := p) (tp ▸ mt)
  have e₂ : M.secret (noting M b a) M.i (cts j) = M.X.K.dec (M.X.K.gen (M.seeds M.i)).2 (List.ofFn (cts j)) := by rw [secret, if_pos rfl, show (noting M b a).seed = M.seeds M.i from k.1]; rfl
  have o₁ : (madeOf M a).old = p.key.committee := by show a.proc.t.committee = _; rw [tp]; rfl
  have o₂ : (madeOf M a).new = p.ρ := by show target a.proc.t = _; rw [tp]; rfl
  have both {x} (h : x ∈ everyone p.t) : x ∈ G.members (madeOf M a).old ∪ G.members (madeOf M a).new := by
    rw [o₁, o₂]; exact (mem_union.1 h).elim (fun u => mem_union_left _ (st.ok.1 u)) (mem_union_right _)
  have half {x y} (hx : x ∈ everyone p.t) (hy : y ∈ everyone p.t) (q c c') := more_half (M := M) (k := q) (c := c) (c' := c') rfl (by rw [o₁, o₂]; exact st.ok.2.2.2.1.symm)
    (by show ((List.ofFn _).drop 2).length = 62; rw [List.length_drop, List.length_ofFn]) (both hx) (both hy) (by rw [o₁]; exact st.ok.2.1.mono st.ok.1) (by rw [o₂]; exact st.ok.2.2.2.2.2) (top_noted o)
    (by rw [List.length_take, List.length_ofFn]; rfl)
  have R : G.members (madeOf M a).new = a.proc.t.receivers := by rw [o₂, tp]; rfl
  have cx : (List.ofFn (M.X.hashOf "task" a.proc.parts)).take 2 ++ (madeOf M a).cx = Refine.Moulin.hashed M.X "task" a.proc.parts := List.take_append_drop ..
  simp only [R, cx] at half
  have e : ringAfter M a cts j = some (if M.i < j then (nameTo M a j, (sealedTo M a j).1, cts j) else (nameTo M a j, cts j, (sealedTo M a j).1)) := if_pos mt
  rw [e, Here.pairKeyAt, tk, if_neg st.some, ps, pt, part_two st.some, part_two st.some, ← number_eq, ← number_eq, ← show List.ofFn (sealedTo M a j).1 = _ from s.1]
  have lt : j < M.i ↔ ¬ M.i < j := ⟨fun u => u.le.not_gt, fun u => lt_of_le_of_ne (not_lt.1 u) ne⟩
  have nl : number a.proc.t.receivers j < number a.proc.t.receivers M.i ↔ ¬ number a.proc.t.receivers M.i < number a.proc.t.receivers j := by omega
  have core (c c' : Ct) (w : Ct × Ct) (f₁ : Handle.from (G := G) (nameTo M a j, c, c') M.i j = (sealedTo M a j).1) (f₂ : Handle.from (G := G) (nameTo M a j, c, c') j M.i = cts j)
      (y₁ : (if M.i < j ↔ number a.proc.t.receivers M.i < number a.proc.t.receivers j then (c, c') else (c', c)) = w)
      (y₂ : (if j < M.i ↔ number a.proc.t.receivers j < number a.proc.t.receivers M.i then (c, c') else (c', c)) = w) :
      xor64 (M.X.prfOf (List.ofFn (H₀.sent j).2) "pair" ([le 2 (number a.proc.t.receivers M.i), le 2 (number a.proc.t.receivers j), Refine.Moulin.hashed M.X "task" a.proc.parts] ++
          [List.ofFn w.1, List.ofFn w.2]))
        (M.X.prfOf (List.ofFn (M.X.K.dec (M.X.K.gen (M.seeds M.i)).2 (List.ofFn (cts j)))) "pair"
          ([le 2 (number a.proc.t.receivers j), le 2 (number a.proc.t.receivers M.i), Refine.Moulin.hashed M.X "task" a.proc.parts] ++ [List.ofFn w.1, List.ofFn w.2])) =
        List.ofFn (M.keyAt (noting M b a) j (some (nameTo M a j, c, c'))) := by
    rw [keyAt, f₁, f₂, e₂]
    by_cases cj : j ∈ G.corrupt
    · have u : (nameTo M a j).own = (H₀.sent j).2 := (if_pos cj).mp s.2
      rw [if_pos cj, show Handle.bare (G := G) (nameTo M a j, c, c') = (madeOf M a, c, c') from rfl]
      dsimp only
      rw [u, half st.member hj, half hj st.member, y₁, y₂, xor_bytes]; rfl
    · have m := (if_neg cj).mp s.2
      have e₁ : M.secret (noting M b a) j (a.sent j) = (H₀.sent j).2 := by rw [secret, if_neg ne, lookup_one (l := (noting M b a).made) m fun u v e => o.1 u v _ m e]; rfl
      rw [if_neg cj, sealed_honest cj, name_honest cj, e₁, half st.member hj, half hj st.member, y₁, y₂, xor_bytes]; rfl
  by_cases c : M.i < j <;> by_cases d : number a.proc.t.receivers M.i < number a.proc.t.receivers j
  · rw [if_pos c, if_pos d]; exact core _ _ (_, _) (if_pos c) (if_neg c.le.not_gt) (if_pos (iff_of_true c d)) (if_pos (by rw [lt, nl]; simp [c, d]))
  · rw [if_pos c, if_neg d]; exact core _ _ (_, _) (if_pos c) (if_neg c.le.not_gt) (if_neg (by simp [c, d])) (if_neg (by rw [lt, nl]; simp [c, d]))
  · rw [if_neg c, if_pos d]; exact core _ _ (_, _) (if_neg c) (if_pos (lt.2 c)) (if_neg (by simp [c, d])) (if_neg (by rw [lt, nl]; simp [c, d]))
  · rw [if_neg c, if_neg d]; exact core _ _ (_, _) (if_neg c) (if_pos (lt.2 c)) (if_pos (iff_of_false c d)) (if_pos (by rw [lt, nl]; simp [c, d]))
/-- The run key toward j. -/
def runKey (M : Machine G) (b : Wallet G) (κ : Ring G) (rid : Dig) (j : Party G) : Dig := M.spot (.keyed (M.keyAt b j (κ j)) (.run rid (rising (κ j) κ.new (pairOf M.i j))))
theorem flows_eq (κ : Ring G) (rid j) : flows M b κ rid j =
    (update (M.spot (.streams (runKey M b κ rid j) (nums (κ j) κ.new M.i j))) .online (M.more b.tops (.pad (M.keyAt b j (κ j)) rid (marks (κ j) κ.new M.i j))),
      update (M.spot (.streams (runKey M b κ rid j) (nums (κ j) κ.new j M.i))) .online (M.more b.tops (.pad (M.keyAt b j (κ j)) rid (marks (κ j) κ.new j M.i)))) := by
  unfold flows
  rw [(further G M b).2.1, (further G M b).2.1]; rfl
theorem same_arc (hG : G.Ok) {h rk} {x y : Party G} (pr : Proper h H.l.task.receivers x y) (hr : H.runs j = List.ofFn rk) (v) :
    MoulinMajority.ByteBlame.Road.Sight.Same H.l.task H.l.party j (update (M.spot (.streams rk (nums h H.l.task.receivers x y))) .online v) (H.arcAt M.X j x y) := fun m => by
  let R := H.l.task.receivers
  have at' (u n) (hu : u ≠ .online) : H.arcAt M.X j x y u n = ((drawn M rk (number R x) (number R y) u false).elim 0 fun d => (d n : Moulin.Fp),
      (drawn M rk (number R x) (number R y) u true).elim 0 fun d => (d n : Fq)) := by
    simp only [Here.arcAt, if_neg hu, if_pos m, Link.streamId, ← number_eq, hr, drawn, R]
    congr 1 <;> split <;> rename_i e <;> rw [e] <;> rfl
  have both (u) (hu : u ≠ .online) (h₁ : (drawn M rk (number R x) (number R y) u false).isSome) (h₂ : (drawn M rk (number R x) (number R y) u true).isSome) :
      update (M.spot (.streams rk (nums h R x y))) .online v u = H.arcAt M.X j x y u := funext fun n => by
    obtain ⟨s, e₁⟩ := Option.isSome_iff_exists.1 h₁; obtain ⟨t, e₂⟩ := Option.isSome_iff_exists.1 h₂
    rw [update_of_ne hu, spot_streams hG pr, at' u n hu, e₁, e₂]; rfl
  refine ⟨fun c => ⟨both _ nofun rfl rfl, both _ nofun rfl rfl⟩, both _ nofun rfl rfl, fun f n => ?_⟩
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (show (drawn M rk (number R x) (number R y) (.opening f) false).isSome from rfl)
  rw [update_of_ne (show Use.opening f ≠ .online from nofun), spot_streams hG pr, at' (.opening f) n nofun, e]; rfl
theorem eval_dealt (u t) : Hop.eval (answers M b a u) (dealt M.i t) =
    let z := sendP (fun _ _ => 0) (Sealed.Core.begun (flows M b a.ring a.proc.rid) t M.i) (afterFirst t M.i); (z.1, { batch := some z.2 }) := by
  simp only [dealt, Hop.eval_bind, Hop.eval_each, Hop.eval_call, Hop.eval_pure, Sealed.Core.eval_send, Sealed.Core.answers]; rfl
theorem greet_changed {u cts} {list : Listing G} {own} (hn : u M.i ≠ a.proc.nonce) :
    M.runs b (a.greet M.i M.W u cts list own) = (some (.nothing, { a with proc.live := false }, none), b) := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.greet
  dsimp only
  rw [runs_one rfl, if_pos (.inr hn)]; rfl
theorem runs_greet {S key ρ key'} (ht : a.proc.t = .reshare S key ρ) (e : key'.committee = key.committee) (nm : Making.Names (G := G) b.tops.read (.reshare S key' ρ) a.proc.parts)
    {u cts} {list : Listing G} {own} (h : list M.i = M.spot (.hash (.part own))) (hn : u M.i = a.proc.nonce) :
    M.runs b (a.greet M.i M.W u cts list own) =
    let rid := M.spot (.hash (.rid a.proc.parts ((Sealed.OnBytes.ChosenMoves.placed a.proc.t (everyone a.proc.t)).map u)))
    let th := M.spot (.hash (.view rid list.common list.row)); let c := greetedBy M a cts rid th
    let z := sendP (fun _ _ => 0) (Sealed.Core.begun (flows M (noting M b a) c.ring rid) a.proc.t M.i) (afterFirst a.proc.t M.i)
    (some (match z.1.1 with | .sent m => .deal m [] [] | _ => .nothing, { c with proc.memory := { batch := some z.2 } }, none), noting M b a) := by
  have cx : M.runs b (contextOf a.proc.t a.proc.parts) = ((madeOf M a).cx, noting M b a) := by
    have two (y : Dig) : List.ofFn (fun k : Fin 62 => nth y (k + 2)) = (List.ofFn y).drop 2 :=
      List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_ofFn]) fun k h₁ h₂ => by
        rw [List.length_ofFn] at h₁
        rw [List.getElem_ofFn, List.getElem_drop, List.getElem_ofFn, nth, dif_pos (by dsimp only; omega)]; exact congrArg y (Fin.ext (by dsimp only; omega))
    unfold contextOf
    rw [if_pos (by rw [ht]), map_eq_pure_bind, Move.runs_bind, runs_context (S := S) (key := key') (by rw [ht]; exact e) (by rw [ht]; exact nm)]
    exact Prod.ext (two _) rfl
  unfold Sealed.OnBytes.ChosenMoves.Seat.greet
  dsimp only
  rw [runs_one rfl, if_neg fun c => c.elim (· (h.trans ((further G M b).1 ⟨Sealed.OnBytes.only (mates M.i a.proc.t) cts, M.i, a.proc.t, own⟩).symm)) (· hn), runs_want, asks_hash further,
    runs_want, asks_hash further, Move.runs_bind, cx]
  dsimp only
  rw [Move.runs_bind, M.runs_hush _ (.via (still_dealt ..) (hush_needs _ _ _ _)), eval_needs further, eval_dealt]
  rfl
end Machine.Move
end Refine.MoulinSealedBound.ChosenMoves
