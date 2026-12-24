import Refine.MoulinUnaided.Statement.HonestPrep
import Refine.MoulinUnaided.Proof.HonestSign
/-! # One turn of an honest network of signers -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Run
open Common _root_.Moulin _root_.MoulinUnaided Classical
variable {O : Calls} {ps : Parties}

theorem fits_app {a b x y} (h : Fits a x) (h' : Fits b y) : Fits (a ++ b) (x ++ y) :=
  fits_append.2 (by rw [← h.1, List.take_left, List.drop_left]; exact ⟨h, h'⟩)
theorem fits_nil : Fits [] [] := ⟨rfl, .nil⟩
/-- The entry x has its form at place j. -/
def Formed (ps : Parties) (j : ℕ) (f : Field) (x : Bytes) : Prop := j ∈ ps.places f.src →
  Fits (match f.route with | .echo _ => f.entryOf ps j | _ => f.sent ps j) x
theorem formed_message {ch : Chan} {fs data} (h : List.Forall₂ (Formed ch.parties ch.place) fs data) :
    Fits (fs.flatMap (·.sent ch.parties ch.place)) (ch.message O ⟨fs, data⟩) ∧ List.Forall₂ (Sized ch) fs data := by
  refine ⟨?_, h.imp fun f x h _ m => (h m).1⟩
  unfold Chan.message
  induction h with
  | nil => exact fits_nil
  | @cons f x _ _ h _ ih =>
    simp only [List.zip_cons_cons, List.flatMap_cons]
    refine fits_app ?_ ih
    unfold Formed Field.sent at *
    split_ifs at h ⊢ with c
    · have := h c
      cases e : f.route <;> simp only [e, List.append_nil] at this ⊢ <;> try exact this
      exact fits_app this (fits_bytes (by simp [List.length_flatMap, Chan.tag, Stream.first, mul_comm]))
    · exact fits_nil
theorem landed_of {ch ch' : Chan} {r y l} (h : ch.receive O r y = .ok (l, ch')) (old : ¬ ch.parties.IsNew ch.place) :
    l.fields = r.fields ∧ l.parties = ch.parties ∧ l.common.length = r.fields.length ∧ l.rest = none := by
  unfold Chan.receive at h
  split at h
  · rename_i l' e
    have : l' = l := by
      simp only [check, bind, Except.bind] at h
      split_ifs at h <;> cases h; rfl
    subst this
    unfold land at e
    dsimp only at e
    split_ifs at e
    cases e
    refine ⟨rfl, rfl, ?_, rfl⟩
    have (ns : List ℕ) (y) : (cut ns y).length = ns.length := by induction ns generalizing y <;> simp [cut, *]
    simp [this]
  · cases h
/-- What all holders share before a reply. -/
structure Core (O : Calls) (ps : Parties) (fs : List Field) (data : ℕ → List Bytes) (ch : ℕ → Chan) (c : Chan) (nx : ℕ) : Prop where
  (alike : Alike ps c.dg ch) (par : c.parties = ps) (np : ¬ c.party) (fine : ∀ f ∈ fs, f.Fine ps) (sends : senders fs ≠ .new)
  same : ∀ j ∈ ps.places .all, (ch j).task = c.task ∧ (c.task = none → (ch j).sid = c.sid) ∧ (ch j).next = nx
  formed : ∀ j ∈ ps.places .all, List.Forall₂ (Formed ps j) fs (data j)
/-- What all holders read from the reply L, with the private bytes own j. -/
structure Read (O : Calls) (ps : Parties) (fs : List Field) (data : ℕ → List Bytes) (L : Landed) (own : ℕ → List Bytes)
    (ch : ℕ → Chan) (c : Chan) (nx : ℕ) : Prop where
  (fields : L.fields = fs) (parties : L.parties = ps) (alike : Alike ps c.dg ch) (par : c.parties = ps) (np : ¬ c.party) (task : c.task = none)
  same : ∀ j ∈ ps.places .all, (ch j).task = none ∧ (ch j).sid = c.sid ∧ (ch j).next = nx
  common : ∀ i f, fs[i]? = some f → f.Lists → L.common.getD i [] = (ps.places f.src).flatMap fun k => (data k).getD i []
  entry : ∀ i f, fs[i]? = some f → f.Lists → ∀ k ∈ ps.places f.src, L.entry i k = (data k).getD i []
  sums : ∀ i f n (u : ℕ → List Fp), fs[i]? = some f → f.route = .summed → f.entry = [.mod P n] → f.src = .signers →
    (∀ k ∈ ps.places .signers, (u k).length = n ∧ (data k).getD i [] = packMod (u k)) → L.values P i = total (ps.places .signers) u n
  count : ∀ j ∈ ps.places .all, (own j).length = fs.length
  routed : ∀ i f (x : ℕ → ℕ → Bytes), fs[i]? = some f → f.route = .handed → (∀ k j, (x k j).length = len (f.entryOf ps k)) →
    (∀ k ∈ ps.places f.src, (data k).getD i [] = (ps.others f.dst k).flatMap (x k)) →
    ∀ j ∈ ps.places .all, j ∈ ps.places f.dst → (own j).getD i [] = (ps.others f.src j).flatMap (x · j)
theorem common_of {ch data} {g : Gather} {dg handed} (same : Alike g.parties dg ch) (sent : g.Sent O ch data) {i f}
    (hf : g.fields[i]? = some f) (c : f.Lists) : (g.landed handed).common.getD i [] = (g.parties.places f.src).flatMap fun j => (data j).getD i [] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  rw [Gather.landed, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
  have : ∀ j ∈ g.parties.places g.fields[i].src, (g.piece i j).take (len (g.fields[i].entryOf g.parties j)) = (data j).getD i [] := fun j hj => by
    obtain ⟨x, ex, lx, ep⟩ := piece_of same sent i hi j hj
    rw [ep, ← lx c, List.take_left, ex]
  unfold Gather.common Field.Lists at *
  cases e : g.fields[i].route <;> simp only [e] at c ⊢ <;> exact List.flatMap_congr this
theorem entry_of {ch data} {g : Gather} {dg handed} (same : Alike g.parties dg ch) (sent : g.Sent O ch data) {i f}
    (hf : g.fields[i]? = some f) (c : f.Lists) {k} (hk : k ∈ g.parties.places f.src) : (g.landed handed).entry i k = (data k).getD i [] := by
  have com := common_of (handed := handed) same sent hf c
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  have lt := List.idxOf_lt_length_of_mem hk
  rw [Landed.entry, show (g.landed handed).fields[i]? = _ from hf]
  dsimp only
  rw [com, show (g.landed handed).parties = g.parties from rfl, cut_map' _ _ _ fun j hj => by
    obtain ⟨x, ex, lx, -⟩ := piece_of same sent i hi j hj; rw [ex, lx c], List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map,
    List.getElem_idxOf]
theorem sum_of {ch data} {g : Gather} {dg handed} (same : Alike g.parties dg ch) (sent : g.Sent O ch data) {i f n} {u : ℕ → List Fp}
    (hf : g.fields[i]? = some f) (r : f.route = .summed) (e : f.entry = [.mod P n]) (src : f.src = .signers)
    (hu : ∀ k ∈ g.parties.places .signers, (u k).length = n ∧ (data k).getD i [] = packMod (u k)) :
    (g.landed handed).values P i = total (g.parties.places .signers) u n := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  have piece k (hk : k ∈ g.parties.places .signers) : g.piece i k = packMod (u k) := by
    obtain ⟨x, ex, -, ep⟩ := piece_of same sent i hi k (src ▸ hk)
    rw [ep, r, List.append_nil, ← ex, (hu k hk).2]
  have each : g.sum i g.fields[i] 0 (.mod P n) = (total (g.parties.places .signers) u n).map ZMod.val := by
    rw [Gather.sum, total, List.map_ofFn, src, e]
    refine congrArg List.ofFn (funext fun a => ?_)
    have read k (hk : k ∈ g.parties.places .signers) : ((Form.mod P n).read ((cut ([Form.mod P n].map Form.len) (g.piece i k)).getD 0 [])).getD a 0 =
        ((u k).getD a 0).val := by
      have fit := fits_pack (u k)
      rw [(hu k hk).1] at fit
      rw [piece k hk, List.map_singleton, cut, List.getD_cons_zero, List.take_of_length_le (by simpa [len] using fit.1.le), Form.read, packMod]
      have := unpack_pack (bits := bitsOf P) (l := (u k).map ZMod.val) fun x hx => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx; exact (ZMod.val_lt z).trans (by rw [bitsOf_P]; decide)
      rw [List.length_map, (hu k hk).1] at this
      show (unpack (bitsOf P) n _).getD a 0 = _
      rw [this, ← ZMod.val_zero (n := Moulin.P), List.getD_map]
    show (if Moulin.P = 0 then _ else _ % Moulin.P) = _
    rw [if_neg (by decide), List.map_congr_left read, ← ZMod.val_natCast]
    refine congrArg ZMod.val ?_
    rw [Nat.cast_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun k _ => ZMod.natCast_zmod_val _)
  rw [Landed.values, Gather.landed, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, Gather.common, r, e, List.zipIdx_singleton, List.flatMap_singleton, each]
  exact read_pack count_P _
theorem total_pad {ch : ℕ → Chan} {dg} (same : Alike ps dg ch) (s input) {n} {v : ℕ → List Fp} (hv : ∀ k ∈ ps.places .signers, (v k).length = n) :
    total (ps.places .signers) (fun k => (ch k).pad O s input (v k)) n = total (ps.places .signers) v n := by
  refine congrArg List.ofFn (funext fun a => ?_)
  have z := congrFun (padsCancel O ps ch s input P n fun i hi =>
    let ⟨a, b, c, _, d⟩ := same i (in_all hi); ⟨a, b, c, fun j hj => d j (in_all hj)⟩) a
  have apply (S : List ℕ) (f : ℕ → Fin n → Fp) : (S.map f).sum a = (S.map fun k => f k a).sum := by induction S <;> simp [*]
  rw [apply] at z
  rw [List.map_congr_left (g := fun k => (v k).getD a 0 + (ch k).zero O s input P n a) fun k hk => ?_, List.sum_map_add, z, Pi.zero_apply, add_zero]
  obtain rfl := hv k hk
  show (Chan.pad O (ch k) s input (v k)).getD a 0 = _
  unfold Chan.pad
  rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ a.isLt, List.getElem_ofFn]; rfl

variable {σ A B : Type} (O ps) (S : ℕ → Session σ A B) (T : Session σ A B) (G : Except Abort (B × (ℕ → Except Abort (Step A))) → Prop)
/-- From this state the network reaches a result that meets G. -/
def Runs (fs : List Field) (data : ℕ → List Bytes) (ch : ℕ → Chan) (st : ℕ → σ) (c : Chan) (sc : σ) (nx : ℕ) : Prop :=
  Core O ps fs data ch c nx → ∀ p ys, (∀ j ∈ ps.places .all, p j = some ⟨ch j, st j, ⟨fs, data j⟩⟩ ∧ ys j = (ch j).message O ⟨fs, data j⟩) →
    ∃ n, G (relayAll O S T n p ys ⟨c, sc, some ⟨fs, ps, fun _ => none⟩, false⟩)
variable {O ps S T G} (fine : ps.Fine) (old : ps.new = 0) {fs data ch} {st : ℕ → σ} {c : Chan} {sc : σ} {nx : ℕ}
include fine old
theorem turn (h : Core O ps fs data ch c nx) (hands : ∀ g : Gather, g.fields = fs → g.parties = ps → Hands g (T.handOut c sc g.products))
    {p : ℕ → Option (Party σ)} {ys} (hp : ∀ j ∈ ps.places .all, p j = some ⟨ch j, st j, ⟨fs, data j⟩⟩ ∧ ys j = (ch j).message O ⟨fs, data j⟩) :
    ∃ (L : Landed) (own : ℕ → List Bytes) (reply : ℕ → Bytes), Read O ps fs data L own (fun j => (ch j).absorb O { L with own := own j }) (c.absorb O L) nx ∧
      (∀ j ∈ ps.places .all, (ch j).receive O ⟨fs, data j⟩ (reply j) = .ok ({ L with own := own j }, (ch j).absorb O { L with own := own j })) ∧
      (∀ k a, T.step (c.absorb O L) sc L = .error a → relayAll O S T (k + 1) p ys ⟨c, sc, some ⟨fs, ps, fun _ => none⟩, false⟩ = .error a) ∧
      ∀ k r c' s', T.step (c.absorb O L) sc L = .ok (r, c', s') →
        let on (r' : Round) (last : Bool) := match (ps.places .all).findSome? fun j => refusal (Party.round O (S j) (p j) (reply j)).1 with
          | some a => .error a
          | none => relayAll O S T k (fun j => (Party.round O (S j) (p j) (reply j)).2)
              (fun j => spoken (Party.round O (S j) (p j) (reply j)).1) ⟨c', s', some ⟨r'.fields, c'.parties, fun _ => none⟩, last⟩
        relayAll O S T (k + 1) p ys ⟨c, sc, some ⟨fs, ps, fun _ => none⟩, false⟩ = match r with
          | .round r' | .store _ r' => on r' false | .last r' => on r' true
          | .done => (fun b => (b, fun j => (Party.round O (S j) (p j) (reply j)).1)) <$> T.atCoordinator s' := by
  let F := ps.places (senders fs)
  let g : Gather := ⟨fs, ps, fun j => if j ∈ F then some (ys j) else none⟩
  have msg j (hj : j ∈ ps.places .all) := formed_message (O := O) (ch := ch j) (fs := fs) (data := data j)
    (by rw [(h.alike j hj).1, (h.alike j hj).2.1]; exact h.formed j hj)
  have sent : g.Sent O ch data := ⟨by simp [Gather.owing, g, F], fun i y e => by
    dsimp only [g] at e ⊢
    split_ifs at e with hi
    cases e
    have := msg i (in_all hi)
    rw [(h.alike i (in_all hi)).1, (h.alike i (in_all hi)).2.1] at this
    exact ⟨(hp i (in_all hi)).2, (hp i (in_all hi)).2 ▸ this.1, this.2⟩⟩
  let handed := T.handOut c sc g.products
  let own j := g.fields.zipIdx.map fun (f, i) => g.own handed j i f
  have notNew {j} (hj : j ∈ ps.places .all) : ¬ ps.IsNew j := by simpa [Parties.places, Parties.IsNew, old] using hj
  have heard j (hj : j ∈ ps.places .all) : (ch j).receive O ⟨fs, data j⟩ (g.reply handed O j) =
      .ok ({ g.landed handed with own := own j }, (ch j).absorb O { g.landed handed with own := own j }) := by
    obtain ⟨l, h1, -, h2, h3⟩ := takes O ch data g handed c.dg h.alike fine h.fine (hands g rfl rfl) sent j hj
    obtain ⟨a, b, n, r⟩ := landed_of h1 (by rw [(h.alike j hj).1, (h.alike j hj).2.1]; exact notNew hj)
    obtain rfl : l = { g.landed handed with own := own j } := by
      obtain ⟨f, q, com, o, rest⟩ := l
      dsimp only at a b n r h2 h3
      subst a r h2
      rw [b, (h.alike j hj).1]
      congr 1
      refine List.ext_getElem (by simp [n, Gather.landed, g]) fun i h1 h2 => ?_
      have := h3 i _ (List.getElem?_eq_getElem (n ▸ h1)) (.inl (notNew hj))
      rw [List.getD_eq_getElem _ _ h1] at this
      simp [this, Gather.landed]
    exact h1
  refine ⟨g.landed handed, own, g.reply handed O, ⟨rfl, rfl, fun j hj => ?_, ?_, ?_, ?_, fun j hj => ?_,
    fun i f hf c => common_of h.alike sent hf c, fun i f hf c k hk => entry_of h.alike sent hf c hk, fun i f n u hf r e src hu => sum_of h.alike sent hf r e src hu,
    fun j _ => by simp [own, g], fun i f x hf r size wrote j _ hj => ?_⟩, heard, ?_⟩
  · obtain ⟨a, b, d, e, k⟩ := h.alike j hj
    have keys (x : Chan) (l) : (x.absorb O l).key = x.key ∧ (x.absorb O l).parties = x.parties ∧ (x.absorb O l).place = x.place ∧
        (x.absorb O l).party = x.party := by unfold Chan.absorb; split <;> simp
    refine ⟨(keys ..).2.1.trans a, (keys ..).2.2.1.trans b, (keys ..).2.2.2.trans d, ?_, fun i hi => by simp only [(keys ..).1]; exact k i hi⟩
    unfold Chan.absorb
    rw [(h.same j hj).1]
    split <;> simp only [e] <;> rfl
  · rw [← h.par]; unfold Chan.absorb; split <;> rfl
  · have := h.np; unfold Chan.absorb; split <;> exact this
  · unfold Chan.absorb; split <;> simp [*]
  · obtain ⟨a, b, d⟩ := h.same j hj
    unfold Chan.absorb
    rw [a]
    split
    · exact ⟨rfl, rfl, d⟩
    · rename_i e; exact ⟨a.trans e, b e, d⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    rw [List.getD_eq_getElem _ _ (by simpa [own, g] using hi)]
    simp only [own, List.getElem_map, List.getElem_zipIdx, zero_add]
    exact routed O ch data g handed c.dg i _ x h.alike sent hf r size wrote j hj
  · have fold := take_all (σ := σ) (ps := ps) (ch := c) (st := sc) (last := false) (fs := fs) (ys := ys) F (fun _ => none)
      (by simp only [F]; cases senders fs <;> simp [Parties.places, List.nodup_range, List.nodup_range']) fun j hj => ⟨hj, rfl, (sent.2 j _ (if_pos hj)).2.1⟩
    refine ⟨fun k a e => ?_, fun k r c' s' e => ?_⟩ <;>
      rw [relayAll, show (⟨c, sc, some ⟨fs, ps, fun _ => none⟩, false⟩ : Coordinator σ).owing = F by simp [Coordinator.owing, Gather.owing, F], fold] <;>
      simp only [bind, Except.bind, Coordinator.close,
        show (⟨fs, ps, fun j => if j ∈ F then some (ys j) else none⟩ : Gather).owing = [] from sent.1, ne_eq, not_true, if_false, h.par] <;>
      rw [show T.step (c.absorb O (Gather.landed _ _)) sc (Gather.landed _ _) = _ from e]
    cases r <;> dsimp only
    exacts [rfl, rfl, rfl, by cases T.atCoordinator s' <;> rfl]
/-- The step to a next round, which every signer sends. -/
def Goes (x : Except Abort (Next × Chan × σ)) (r : Round) (ch : Chan) (s : σ) : Prop := x = .ok (.round r, ch, s) ∨ ∃ y, x = .ok (.store y r, ch, s)
omit fine old in
variable (O ps S T G) in
/-- The steps x of the signers and y of the coordinator open a round from which the network goes on. -/
def Onward (x : ℕ → Except Abort (Next × Chan × σ)) (y : Except Abort (Next × Chan × σ)) : Prop :=
  ∃ (fs : List Field) (data : ℕ → List Bytes) (ch : ℕ → Chan) (st : ℕ → σ) (c : Chan) (sc : σ) (dc : List Bytes) (nx : ℕ),
    (∀ j ∈ ps.places .all, Goes (x j) ⟨fs, data j⟩ (ch j) (st j)) ∧ Goes y ⟨fs, dc⟩ c sc ∧ Core O ps fs data (fun j => (ch j).sent) c nx ∧
      Runs O ps S T G fs data (fun j => (ch j).sent) st c sc nx
omit fine old in
variable (ps G) in
/-- The coordinator refuses, or it goes on and a signer refuses, in each case as G allows. -/
def Stops (x : ℕ → Except Abort (Next × Chan × σ)) (y : Except Abort (Next × Chan × σ)) : Prop := (∃ a, y = .error a ∧ G (.error a)) ∨
  (∃ r c s, Goes y r c s) ∧ (∃ j ∈ ps.places .all, ∃ a, x j = .error a) ∧
    ∀ j ∈ ps.places .all, (∃ a, x j = .error a ∧ G (.error a)) ∨ ∃ r ch s, x j = .ok (.round r, ch, s)
theorem Runs.either (hands : ∀ g : Gather, g.fields = fs → g.parties = ps → Hands g (T.handOut c sc g.products))
    (go : ∀ L own ch₁, Read O ps fs data L own ch₁ (c.absorb O L) nx → (∀ j, ch₁ j = (ch j).absorb O { L with own := own j }) →
      Onward O ps S T G (fun j => (S j).step (ch₁ j) (st j) { L with own := own j }) (T.step (c.absorb O L) sc L) ∨
        Stops ps G (fun j => (S j).step (ch₁ j) (st j) { L with own := own j }) (T.step (c.absorb O L) sc L)) :
    Runs O ps S T G fs data ch st c sc nx := fun h p ys hp => by
  obtain ⟨L, own, reply, read, heard, halt, step⟩ := turn (S := S) fine old h hands hp
  rcases go L own _ read fun _ => rfl with ⟨fs', data', ch', st', c', sc', dc, nx', hs, hc, core, on⟩ | ⟨a, e, ok⟩ | ⟨⟨r, c', s', hc⟩, ⟨j, hj, a, e⟩, each⟩
  · have said j (hj : j ∈ ps.places .all) : refusal (Party.round O (S j) (p j) (reply j)).1 = none ∧
        (Party.round O (S j) (p j) (reply j)).2 = some ⟨(ch' j).sent, st' j, ⟨fs', data' j⟩⟩ ∧
        spoken (Party.round O (S j) (p j) (reply j)).1 = (ch' j).sent.message O ⟨fs', data' j⟩ := by
      have here : (ch' j).place ∈ (ch' j).parties.places (senders fs') := by
        obtain ⟨a, b, -⟩ := core.alike j hj
        rw [show (ch' j).parties = ps from a, show (ch' j).place = j from b]
        cases e : senders fs'
        · simpa [Parties.places, old] using hj
        · exact absurd e core.sends
        · exact hj
      rcases hs j hj with e | ⟨y, e⟩ <;> simp only [(hp j hj).1, Party.round, heard j hj, bind, Except.bind, e, if_pos here] <;>
        exact ⟨rfl, trivial, rfl⟩
    obtain ⟨n, hn⟩ := on core _ _ fun j hj => (said j hj).2
    refine ⟨n + 1, ?_⟩
    rcases hc with e | ⟨y, e⟩ <;> rw [step n _ _ _ e] <;> dsimp only <;>
      rw [List.findSome?_eq_none_iff.2 fun j hj => (said j hj).1, core.par] <;> exact hn
  · exact ⟨1, halt 0 a e ▸ ok⟩
  · refine ⟨1, ?_⟩
    obtain ⟨b, eb⟩ : ∃ b, (ps.places .all).findSome? (fun j => refusal (Party.round O (S j) (p j) (reply j)).1) = some b :=
      Option.ne_none_iff_exists'.1 fun z => by
        have := List.findSome?_eq_none_iff.1 z j hj
        simp only [(hp j hj).1, Party.round, heard j hj, bind, Except.bind, e, refusal] at this
        cases this
    obtain ⟨i, hi, ei⟩ := List.exists_of_findSome?_eq_some eb
    have : G (.error b) := by
      rcases each i hi with ⟨a, e, ok⟩ | ⟨r, u, v, e⟩ <;> simp only [(hp i hi).1, Party.round, heard i hi, bind, Except.bind, e, refusal] at ei <;> cases ei
      exact ok
    rcases hc with e | ⟨y, e⟩ <;> rw [step 0 _ _ _ e] <;> dsimp only <;> rw [eb] <;> exact this
theorem Runs.next (hands : ∀ g : Gather, g.fields = fs → g.parties = ps → Hands g (T.handOut c sc g.products))
    (go : ∀ L own ch₁ c₁, Read O ps fs data L own ch₁ c₁ nx → (c.task = none → c₁.sid = c.sid) →
      Onward O ps S T G (fun j => (S j).step (ch₁ j) (st j) { L with own := own j }) (T.step c₁ sc L)) :
    Runs O ps S T G fs data ch st c sc nx :=
  Runs.either fine old hands fun L own ch₁ read _ => .inl (go L own ch₁ _ read fun e => by simp only [Chan.absorb, e])
theorem Runs.last (hands : ∀ g : Gather, g.fields = fs → g.parties = ps → Hands g (T.handOut c sc g.products))
    (go : ∀ L own ch₁ c₁, Read O ps fs data L own ch₁ c₁ nx → (c.task = none → c₁.sid = c.sid) → ∃ c' sc' b, T.step c₁ sc L = .ok (.done, c', sc') ∧ T.atCoordinator sc' = .ok b ∧
      ∀ out, (∀ j ∈ ps.places .all, out j = match (S j).step (ch₁ j) (st j) { L with own := own j } with
        | .error a => .error a | .ok (.done, _, s) => .done <$> (S j).atParty s | _ => out j) → G (.ok (b, out))) :
    Runs O ps S T G fs data ch st c sc nx := fun h p ys hp => by
  obtain ⟨L, own, reply, read, heard, -, step⟩ := turn (S := S) fine old h hands hp
  obtain ⟨c', sc', b, e, e', hG⟩ := go L own _ _ read fun e => by simp only [Chan.absorb, e]
  refine ⟨1, ?_⟩
  rw [step 0 _ _ _ e]
  dsimp only
  rw [e']
  refine hG _ fun j hj => ?_
  simp only [(hp j hj).1, Party.round, heard j hj, bind, Except.bind]
  rcases (S j).step _ (st j) _ with a | ⟨_ | _ | _ | _, _, _⟩ <;> rfl
omit fine old in
variable (O ps S T G) in
/-- The network goes on, or it stops as G allows. -/
abbrev Fork (x : ℕ → Except Abort (Next × Chan × σ)) (y : Except Abort (Next × Chan × σ)) : Prop := Onward O ps S T G x y ∨ Stops ps G x y
theorem Runs.step (hands : ∀ g : Gather, g.fields = fs → g.parties = ps → Hands g (T.handOut c sc g.products))
    (go : ∀ L own ch₁ c₁, Read O ps fs data L own ch₁ c₁ nx → (c.task = none → c₁.sid = c.sid) →
      Fork O ps S T G (fun j => (S j).step (ch₁ j) (st j) { L with own := own j }) (T.step c₁ sc L)) :
    Runs O ps S T G fs data ch st c sc nx :=
  Runs.either fine old hands fun L own ch₁ read _ => go L own ch₁ _ read fun e => by simp only [Chan.absorb, e]
omit fine old in
theorem parties_or {x : ℕ → Except Abort (Next × Chan × σ)} {y r c s} {P : ℕ → Prop}
    (h : ∀ j ∈ ps.places .all, (∃ a, x j = .error a ∧ G (.error a)) ∨ P j)
    (go : ∀ j ∈ ps.places .all, P j → ∃ r ch s, x j = .ok (.round r, ch, s)) (hy : Goes y r c s) :
    Stops ps G x y ∨ ∀ j ∈ ps.places .all, P j := by
  by_cases all : ∀ j ∈ ps.places .all, P j
  · exact .inr all
  push Not at all
  obtain ⟨j, hj, no⟩ := all
  obtain ⟨a, e, -⟩ := (h j hj).resolve_right no
  exact .inl (.inr ⟨⟨_, _, _, hy⟩, ⟨j, hj, _, e⟩, fun i hi => (h i hi).imp id (go i hi)⟩)
omit fine old in
theorem Fork.congr {x x' : ℕ → Except Abort (Next × Chan × σ)} {y y'} (h : Fork O ps S T G x' y') (e : ∀ j ∈ ps.places .all, x j = x' j)
    (e' : y = y') : Fork O ps S T G x y := by
  subst e'
  rcases h with ⟨fs, d, ch, st, c, sc, dc, nx, h1, h2⟩ | h | ⟨h1, ⟨j, hj, a, h2⟩, h3⟩
  · exact .inl ⟨fs, d, ch, st, c, sc, dc, nx, fun j hj => e j hj ▸ h1 j hj, h2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, ⟨j, hj, a, e j hj ▸ h2⟩, fun i hi => e i hi ▸ h3 i hi⟩)
omit fine old in
/-- Some signers refuse in place of the step x'. -/
theorem Fork.masked {α} {x : ℕ → Except Abort (Next × Chan × σ)} {x' : ℕ → Except Abort (Round × α)} {f : ℕ → Round × α → Chan × σ} {y}
    (h : Fork O ps S T G (fun j => do let p ← x' j; pure (.round p.1, f j p)) y)
    (e : ∀ j ∈ ps.places .all, (x j = do let p ← x' j; pure (.round p.1, f j p)) ∨ ∃ a, x j = .error a ∧ G (.error a)) : Fork O ps S T G x y := by
  by_cases all : ∀ j ∈ ps.places .all, x j = do let p ← x' j; pure (.round p.1, f j p)
  · exact h.congr all rfl
  push Not at all
  obtain ⟨j, hj, no⟩ := all
  obtain ⟨a, ea, -⟩ := (e j hj).resolve_left no
  rcases h with ⟨fs, d, ch, st, c, sc, dc, nx, h1, h2, -⟩ | h | ⟨h1, -, h3⟩
  · refine .inr (.inr ⟨⟨_, _, _, h2⟩, ⟨j, hj, a, ea⟩, fun i hi => (e i hi).elim (fun e => .inr ?_) .inl⟩)
    rcases h1 i hi with g | ⟨_, g⟩
    · exact ⟨_, _, _, e.trans g⟩
    · dsimp only at g
      cases ex : x' i <;> rw [ex] at g <;> cases g
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, ⟨j, hj, a, ea⟩, fun i hi => (e i hi).elim (fun e => e ▸ h3 i hi) .inl⟩)
omit fine old in
theorem _root_.Refine.MoulinUnaided.Wire.Passes.or {α} {x : Except Abort α} {R} (h : Passes x R) : (∃ a, x = .error a ∧ Tested a) ∨ ∃ y, x = .ok y ∧ R y := by
  cases x; exacts [.inl ⟨_, rfl, h⟩, .inr ⟨_, rfl, h⟩]
omit fine old in
theorem Read.core {L own ch₁ c₁ fs' data'} (h : Read O ps fs data L own ch₁ c₁ nx) (fine : ∀ f ∈ fs', f.Fine ps) (sends : senders fs' ≠ .new)
    (formed : ∀ j ∈ ps.places .all, List.Forall₂ (Formed ps j) fs' (data' j)) :
    Core O ps fs' data' (fun j => (ch₁ j).sent) c₁ ((nx + 1) % 2 ^ 16) :=
  ⟨h.alike, h.par, h.np, fine, sends, fun j hj => ⟨(h.same j hj).1.trans h.task.symm, fun _ => (h.same j hj).2.1,
    by rw [← (h.same j hj).2.2]; rfl⟩, formed⟩
end Refine.MoulinUnaided.Wire.Run
