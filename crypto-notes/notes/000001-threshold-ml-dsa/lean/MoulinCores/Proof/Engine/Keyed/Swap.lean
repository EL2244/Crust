import MoulinCores.Proof.Engine.Keyed.Sends

/-! # Second kind on keys: the game above the stack is the middle game, with pads and pieces from the hidden streams -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire (Label Message Table Desk Rings With look)
open SeedEngine.Keyed.Proof
open Run.Frame Frame.Supply Enters
open Run.Swap (hosting barePorts lift serve_port serve_hashed serve_look serve_quiet aside_serve port_map)
open Stack (move Firm Step remark isLate blend keysOf)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (g : K.streams.long.Streams)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key) {Q : Type} {A : Q → Type} (e : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c))
  (f : L.Key → (z : Pad p (F.Dg × p.Crew)) → Prog Q A (z.Val F.rings))

/-- The ports go down the stack, pads of honest pairs go to `f`, and other pads come from their keys. -/
def below : (c : K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew)) → K.Memory Z → Prog Q A (L.Ans RB c × K.Memory Z)
  | .inl c, s => (Stack.bare K X opens Z w c s).via e
  | .inr z, s => (·, s) <$> if z.2.1 ∈ quiet C then f z.1 z.2 else pure (L.pad z.1 z.2)
/-- The layer key of a pair, and the pieces of the hidden seed, in the streams `g`. -/
def pairKey (a : Sym2 p.Party) : L.Key := L.cut (g (.inr (.inr (.inl a), L.label)))
@[inherit_doc pairKey] def seedPieces (d : F.Dg) : F.rings.Secrets := L.pieces d (g (.inr (.inl C', L.release d)))
/-- The answers to the calls of the middle game. -/
def hid : (c : ((F.setting C C').Both ⊕ Pad p (F.Dg × p.Crew)) ⊕ F.Dg) → Prog Q A (Mid F C C' c)
  | .inl (.inl c) => e c | .inl (.inr z) => f (pairKey L g z.1) z | .inr d => pure (seedPieces L g d)
/-- Marks that name nothing. -/
def blank (m : Name → View → Option F.rings.Marks) : Name → View → Option F.rings.Marks := fun a v => (m a v).map fun _ => unmarked _
/-- The memory of the game on keys, read from that of the middle game. -/
def abs (u : St Z × List (Title F.Dg)) : Home L × K.Memory Z :=
  ({ toHome := remark (blank u.1.1.desk.marks) u.1.1, keys j := if j ∈ u.1.2.2.keyed then some (keysOf Z w L.toLayer u.1.2.1 j) else none, log := u.2 }, u.1.2.1)
/-- A party that holds layer keys has admitted its run. -/
def Sure (u : St Z × List (Title F.Dg)) : Prop := Firm u.1.2.1 ∧ ∀ j ∈ u.1.2.2.keyed, 1 < p.N ∧ Stack.Admitted u.1.2.1 j
/-- The host of the game on keys. -/
def hostK : (c : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party) → Home L → Code B RB L (Reply K RB c × Home L)
  | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn L ν N key x s

theorem port_up {Q' β : Type} {A' : Q' → Type} (h : (c : Q') → Prog Q A (A' c)) (x : Prog Q' A' β) : (port (F := F) x).via (up (up h)) = port (x.via h) := by
  simp only [port, via_via, via_call, up]
theorem lifted_up {Q' β : Type} {A' : Q' → Type} (emb : (c : (F.setting C C').Both) → Prog Q' A' (Both.Ans _ c)) (h : (c : Q') → Prog Q A (A' c))
    (x : F.Code (F.setting C C').Both (Both.Ans _) β) : (lifted emb x).via (up (up h)) = lifted (fun c => (emb c).via h) x := by
  rw [lifted, lifted, via_via]
  congr; funext c
  rcases c with (c | z) | z
  exacts [port_up .., via_call .., via_call ..]
theorem outer_serve {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s) :
    (outer L x).serve (lift (lift (below X L opens Z w e f))) s = port (((x.serve (K.stack X opens Z w) s).via drop).via e) := by
  rw [outer, serve_port, serve_via, via_serve, via_serve]
  congr; funext c s
  exact serve_call ..
theorem raised_serve {β : Type} (y : F.Code (K.Port B) (Port.Ans RB) β) (s) :
    (y.via (R' := Two (Two (L.Ans RB) fun _ => Out) Table.Val) fun | .inl (.inl c) => outer L (call c) | .inl (.inr z) => hashed z | .inr z => look z).serve
      (lift (lift (below X L opens Z w e f))) s = lifted e (y.serve (lift (lift (Stack.bare K X opens Z w))) s) := by
  rw [serve_via, lifted, via_serve]
  congr; funext c s
  rcases c with (c | z) | z
  · simp only [outer_serve, serve_call, lift, via_via, via_call, port, Stack.bare]
  · simp only [serve_hashed, lift, via_map, via_call]
  · simp only [serve_look, lift, via_map, via_call]

theorem keys_step {s s' : K.Memory Z} (h : Firm s) (st : Step s s') {j} (a : Stack.Admitted s j) : keysOf Z w L.toLayer s' j = keysOf Z w L.toLayer s j :=
  funext fun i => ite_congr rfl (fun _ => rfl) fun _ => congrArg L.cut (Stack.known_step K Z w (st.2 (h j a)) _ _)
theorem common_hash (z) (u : St Z) : common X L opens Z w ν N key (.inl z) u = (·, u) <$> hashed z := by
  simp only [common, relay, serve_map, serve_call, hosting, Functor.map_map]
theorem common_derive {u : St Z} (j) : common X L opens Z w ν N key (.inr (.inr j)) u = pure (1 < p.N ∧ Stack.Admitted u.2.1 j, u.1, u.2.1,
    if 1 < p.N ∧ Stack.Admitted u.2.1 j then { u.2.2 with keyed := insert j u.2.2.keyed } else u.2.2) := by
  rw [common, relay, down, Stack.derive_eq]
  by_cases h : 1 < p.N ∧ Stack.Admitted u.2.1 j
  · rw [if_pos h, if_pos h, eq_true h]; simp
  · rw [if_neg h, if_neg h, eq_false h]; simp
variable {x : F.Turn (K.Post B)} (hx : isLate (.inr x) = false)
include hx
theorem common_plain (u : St Z) : (fun r => (r.1, r.2.1, r.2.2.1)) <$> common X L opens Z w ν N key (.inr (.inl x)) u =
    (fun r => (r.1.1, r.2, r.1.2)) <$> (plain X L opens Z w x u.2.1).serve (hosting ν N (barePorts F C C') key) u.1 := by
  rw [common, ← relay_plain X L opens Z w hx, serve_map, Functor.map_map, Functor.map_map]
theorem plain_remark (s m) (h : F.Home C C') : (plain X L opens Z w x s).serve (hosting ν N (barePorts F C C') key) (remark m h) =
    (fun r => (r.1, remark m r.2)) <$> (plain X L opens Z w x s).serve (hosting ν N (barePorts F C C') key) h :=
  Stack.serve_abs_calls (remark m) (fun c s y => Stack.hosting_remark ν N _ key m c s y) (plain_early X L opens Z w hx s) h
theorem common_leaves {u : St Z} (h : Firm u.2.1) : Common.Leaves (fun r => r.2.2.2.keyed = u.2.2.keyed ∧ (Firm r.2.2.1 ∧ Step u.2.1 r.2.2.1) ∧
    r.2.1.desk.marks = u.1.desk.marks) (common X L opens Z w ν N key (.inr (.inl x)) u) := by
  refine Ends.and (Ends.map' (Stack.leaves_fst _ (relay_keyed X L opens Z w hx u.2) u.1) fun _ y => y)
    (leaves_of_map (x := common X L opens Z w ν N key (.inr (.inl x)) u) (f := fun r => (r.1, r.2.1, r.2.2.1))
      (P := fun r => (Firm r.2.2 ∧ Step u.2.1 r.2.2) ∧ r.2.1.desk.marks = u.1.desk.marks) ?_)
  rw [common_plain X L opens Z w ν N key hx]
  refine Ends.map' (Ends.and (Stack.leaves_fst _ (plain_step X L opens Z w x h) u.1) (P' := fun r => r.2.desk.marks = u.1.desk.marks) ?_) fun _ y => y
  rw [show u.1 = remark u.1.desk.marks u.1 from rfl, plain_remark X L opens Z w ν N key hx]
  exact Ends.map _ fun _ => rfl
omit hx

theorem turn_early (hx : isLate (.inr x) = false) (s : Home L) : turn L ν N key (.inl x) s = (fun r => (r.1, { s with toHome := r.2 })) <$>
    (hosting ν N (K.barring B RB L.own) key (.inr x) s.toHome).via fun | .inl (.inl c) => outer L (call c) | .inl (.inr z) => hashed z | .inr z => look z := by
  cases x
  case late => exact absurd hx (by simp [isLate])
  all_goals rfl
theorem host_early {Q' : Type} {A' : Q' → Type} (emb snd) (hx : isLate (.inr x) = false) (u) : hostBy (Q := Q') (A := A') X L opens Z w ν N key emb snd (.inr (.inl x)) u =
    (fun r => (r.1, r.2, u.2)) <$> lifted emb (common X L opens Z w ν N key (.inr (.inl x)) u.1) := by
  cases x
  case late => exact absurd hx (by simp [isLate])
  all_goals rfl
theorem late_or (x : F.Turn (K.Post B)) : isLate (.inr x) = false ∨ ∃ y m, x = .late y m := by
  cases x <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩
theorem step_keyed (t : Notes F C C') (y : MoulinCores.Call p) (r l) : (t.step y r l).keyed = t.keyed := by
  unfold Notes.step; split <;> rfl
/-- **The invariant stays.** -/
theorem host_sure {Q' : Type} {A' : Q' → Type} (emb snd) (c u) (h : Sure Z u) :
    Common.Leaves (fun r => Sure Z r.2) (hostBy (Q := Q') (A := A') X L opens Z w ν N key emb snd c u) := by
  rcases c with z | x | j
  · show Common.Leaves _ (_ <$> lifted emb (common X L opens Z w ν N key (.inl z) u.1))
    rw [common_hash]
    exact Ends.map' (Ends.via (Ends.map _ (P' := fun r => r.2 = u.1) fun _ => rfl) _) fun r y => by rw [y]; exact h
  · rcases late_or x with hx | ⟨y, m, rfl⟩
    · rw [host_early X L opens Z w ν N key emb snd hx]
      exact Ends.map' (Ends.via (common_leaves X L opens Z w ν N key hx h.1) _) fun r y =>
        ⟨y.2.1.1, fun j a => ⟨(h.2 j (y.1 ▸ a)).1, y.2.1.2.1 j (h.2 j (y.1 ▸ a)).2⟩⟩
    · rw [hostBy, lateBy]
      split
      · refine Ends.seq _ fun r => ?_
        dsimp only
        split
        · exact Ends.seq _ fun _ => ⟨h.1, fun j a => h.2 j (step_keyed .. ▸ a)⟩
        · exact ⟨h.1, fun j a => h.2 j (step_keyed .. ▸ a)⟩
      · exact h
  · show Common.Leaves _ (_ <$> lifted emb (common X L opens Z w ν N key (.inr (.inr j)) u.1))
    rw [common_derive]
    refine ⟨h.1, fun i a => ?_⟩
    dsimp only at a
    split at a
    · next y => exact (Set.mem_insert_iff.1 a).elim (fun z => z ▸ y) (h.2 i)
    · exact h.2 i a

/-! ## One move -/
theorem lifted_map {β γ : Type} (φ : β → γ) (y : F.Code (F.setting C C').Both (Both.Ans _) β) : lifted e (φ <$> y) = φ <$> lifted e y := via_map ..
theorem note_blank (W : Desk F.rings) (m Bk) (y : MoulinCores.Call p) (r) :
    ({ W with marks := blank W.marks } : Desk F.rings).note (fun _ => default) (unmarked _) Bk y r =
      ({ (W.note (fun _ => default) m Bk y r).1 with marks := blank (W.note (fun _ => default) m Bk y r).1.marks }, (W.note (fun _ => default) m Bk y r).2) := by
  rcases y with _ | _ | ⟨n, y⟩ | _ | _ <;> try rfl
  cases y <;> rcases r with _ | r <;> try rfl
  simp only [Desk.note]
  congr 2; funext a v
  simp only [blank, update_apply]
  split_ifs with h₁
  · subst h₁
    simp only [update_apply]
    split_ifs with h₂
    · cases W.marks _ _ <;> rfl
    · rfl
  · rfl
theorem admits_blank (W : Desk F.rings) (m) (y : MoulinCores.Call p) : ({ W with marks := m } : Desk F.rings).Admits N y ↔ W.Admits N y := by
  rcases y with _ | _ | ⟨n, y⟩ | _ | _ <;> rfl
theorem pad_serve {u : St Z × List (Title F.Dg)} {j i} (hi : i ≠ j) (z : Pad p (F.Dg × p.Crew)) (hz : z.1 = s(j, i)) :
    (port (F := F) (call (R := L.Ans RB) (.inr (keysOf Z (blend Z L.own w g) L.toLayer u.1.2.1 j i, z)))).serve
      (lift (lift (below X L opens Z (blend Z L.own w g) e f))) u.1.2.1 = (·, u.1.2.1) <$> Prog.via (up (up (hid L g e f)))
        (if z.1 ∈ quiet C then port (call (R := Mid F C C') (.inl (.inr z))) else pure (L.pad (layerKey L Z w u.1.2.1 z.1) z)) := by
  rw [serve_port, serve_call, below, port_map, keysOf, if_neg hi, ← hz]
  by_cases q : z.1 ∈ quiet C
  · rw [if_pos q, if_pos q, port_up, via_call, Stack.known_hidden Z L.own w g (Set.mem_insert ..) ((Stack.hidden_pair _).2 q)]; rfl
  · rw [if_neg q, if_neg q, Stack.known_open Z L.own w g fun y => q ((Stack.hidden_pair _).1 y.2)]; rfl
theorem seed_serve {s : K.Memory Z} {j} (a : Stack.Admitted s j) {U : Sets p.Party p.f} (hU : j ∉ U.1) (d) :
    ((·.elim 0 (L.pieces _)) <$> outer L (K.read j (.inl U) (L.release d))).serve (lift (lift (below X L opens Z (blend Z L.own w g) e f))) s =
      (·, s) <$> Prog.via (up (up (hid L g e f))) (if U = C' then port (call (R := Mid F C C') (.inr d)) else pure (pieces L Z w s d U)) := by
  rw [serve_map, outer_serve, Stack.read_serve, Stack.streamed_pos K Z _ (a := .inl U) _ a hU]
  by_cases q : U = C'
  · subst q
    rw [if_pos rfl, Stack.known_hidden Z L.own w g (Set.mem_insert_of_mem _ ⟨d, rfl⟩) ((Stack.hidden_seed _).2 rfl)]; rfl
  · rw [if_neg q, Stack.known_open Z L.own w g fun y => q ((Stack.hidden_seed _).1 y.2), pieces, if_neg q]; rfl
theorem host_abs (c u) (h : Sure Z u) : (fun r => (r.1, abs L Z (blend Z L.own w g) r.2)) <$>
    (hostBy X L opens Z w ν N key (fun c => call (R := Mid F C C') (.inl (.inl c))) (sendM L Z w key) c u).via (up (up (hid L g e f))) =
      stacked (hostK L ν N key) (lift (lift (below X L opens Z (blend Z L.own w g) e f))) c (abs L Z (blend Z L.own w g) u) := by
  have up' {β : Type} (y : F.Code (F.setting C C').Both (Both.Ans _) β) :
      (lifted (fun c => call (R := Mid F C C') (.inl (.inl c))) y).via (up (up (hid L g e f))) = lifted e y :=
    (lifted_up ..).trans (congrArg (lifted · y) (funext fun c => via_call ..))
  rcases c with z | x | j
  · show _ <$> Prog.via _ (_ <$> lifted _ (common X L opens Z w ν N key (.inl z) u.1)) = _
    rw [common_hash, via_map, up', lifted_map]
    simp only [stacked, hostK, serve_map, serve_hashed, Functor.map_map]
    rfl
  · rcases late_or x with hx | ⟨y, m, rfl⟩
    · rw [host_early X L opens Z w ν N key _ _ hx, via_map, up', stacked, hostK, turn_early L ν N key hx, serve_map, raised_serve, host_barred,
        plain_blend, Functor.map_map, Functor.map_map, ← lifted_map, ← lifted_map]
      refine congrArg _ ?_
      erw [plain_remark X L opens Z w ν N key hx]
      rw [Functor.map_map, Functor.map_map]
      refine (Stack.map_congr_leaves (common_leaves X L opens Z w ν N key hx h.1) (g := (fun r => (r.1,
        ({ (abs L Z (blend Z L.own w g) u).1 with toHome := remark (blank u.1.1.desk.marks) r.2.1 }, r.2.2))) ∘ fun r => (r.1, r.2.1, r.2.2.1))
        fun r y => ?_).trans ?_
      · simp only [abs, comp, y.1, y.2.2]
        congr 3; funext j
        exact ite_congr rfl (fun a => congrArg some (keys_step L Z _ h.1 y.2.1.2 (h.2 j a).2)) fun _ => rfl
      · rw [comp_map, common_plain X L opens Z w ν N key hx, Functor.map_map]; rfl
    · rw [hostBy, lateBy, stacked, hostK, turn, via_ite, apply_ite (Functor.map _), serve_ite, apply_ite (Functor.map _)]
      refine ite_congr (propext (and_congr_right fun _ => and_congr (admits_blank N _ _ y).symm (forall₂_congr fun j _ => by simp [abs]))) (fun ok => ?_) fun _ => rfl
      rw [via_bind, via_via, serve_seq, serve_quiet (g' := fun | .inl z => hashed z | .inr z => pure z.refuse) (by rintro (z | z) s; exacts [serve_hashed .., rfl]),
        bind_map_left, map_bind, map_bind]
      refine congr (congrArg _ (congrArg (Prog.via · _) (funext ?_))) (funext fun r => ?_)
      · rintro (z | z)
        exacts [via_call .., rfl]
      have nb := note_blank u.1.1.desk (named L Z w u.1.2 y) r.2 y r.1
      dsimp only
      erw [nb]
      dsimp only
      rw [show ((u.1.1.desk.note (fun _ => default) (named L Z w u.1.2 y) r.2 y r.1).2.bind fun m => (r.2.requests[m.2.attempt.1]?).map (m, ·)) =
        (booked L Z w y u.1 r).2 from rfl]
      rcases hb : (booked L Z w y u.1 r).2 with _ | ⟨⟨j, l⟩, req⟩ <;> dsimp only
      · simp only [via_pure, map_pure, serve_pure, abs, step_keyed]; rfl
      · have kj : j ∈ u.1.2.2.keyed := by simpa [abs] using ok.2.2 j (booked_some L Z w hb).1
        rw [via_bind, map_bind, serve_seq, sendM, send_via]
        erw [send_serve _ _ _ _ _ _ (fun z => serve_look _ z _) l (fun i hi => ?_) fun U hU => seed_serve X L opens Z w g e f (h.2 j kj).2 hU _]
        · rw [bind_map_left, map_bind]
          refine congrArg _ (funext fun m => ?_)
          simp only [via_pure, map_pure, serve_pure, abs, step_keyed]; rfl
        · rw [show (abs L Z (blend Z L.own w g) u).1.keys j = some (keysOf Z (blend Z L.own w g) L.toLayer u.1.2.1 j) from if_pos kj]
          cases l <;> exact pad_serve X L opens Z w g e f (u := u) hi (s(j, i), _, _) rfl
  · show _ <$> Prog.via _ (_ <$> lifted _ (common X L opens Z w ν N key (.inr (.inr j)) u.1)) = _
    rw [common_derive, stacked, hostK, turn]
    by_cases kj : j ∈ u.1.2.2.keyed
    · rw [if_pos (h.2 j kj), if_neg (by simp [abs, kj]), Set.insert_eq_of_mem kj, eq_true (h.2 j kj)]; rfl
    · rw [if_pos (show (abs L Z (blend Z L.own w g) u).1.keys j = none from if_neg kj), serve_map, outer_serve, Stack.derive_eq]
      have same : Stack.Admitted (abs L Z (blend Z L.own w g) u).2 j = Stack.Admitted u.1.2.1 j := rfl
      rw [same]
      by_cases a : 1 < p.N ∧ Stack.Admitted u.1.2.1 j
      · rw [if_pos a, if_pos a, eq_true a]
        refine congrArg Prog.ret (Prod.ext (by simp) (Prod.ext ?_ rfl))
        simp only [abs]
        congr 1; funext i
        by_cases y : i = j <;> simp [y]
      · rw [if_neg a, if_neg a, eq_false a]
        refine congrArg Prog.ret (Prod.ext (by simp) (Prod.ext ?_ rfl))
        simp only [abs]
        congr 1; funext i
        by_cases y : i = j <;> simp [y, kj]

/-- **The game on keys above the stack is the middle game.** -/
theorem swap (P : Opened → Player K B RB (Bytes × Sig)) :
    Prod.fst <$> (run L ν N P).serve (below X L opens Z (blend Z L.own w g) e f) (K.first Z w) = (middle X L opens Z w ν N P).via (hid L g e f) := by
  have r : run L ν N P = aside (fun _ => unif Out) (aside Table.law do
      let key ← sample (ideal Stock.key); let o ← sample (opened key.2.1)
      let r ← (P o).serve (hostK L ν N key) {}
      pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed, r.2.log)) := by
    unfold run
    congr! 8
    funext c s; cases c <;> rfl
  rw [r, middle, playBy, aside_serve, aside_serve, aside_map, aside_map, aside_via, aside_via]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, Stack.serve_stacked, via_serve]
  refine congrArg _ (funext fun key => congrArg _ (funext fun o => ?_))
  have := serve_abs_inv (abs L Z (blend Z L.own w g)) (host_abs X L opens Z w g ν N key e f)
    (fun c u h => Ends.via (host_sure X L opens Z w ν N key _ _ c u h) _) (P o) (s := (({}, K.first Z w, {}), [])) ⟨Stack.firm_first w, nofun⟩
  rw [show (({} : Home L), K.first Z w) = abs L Z (blend Z L.own w g) (({}, K.first Z w, {}), []) from by simp [abs]; rfl, ← this, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  have a {Q' : Type} {A' : Q' → Type} : accepts (hashed (F := F) (A := A')) 55 key.pub.pk r.1.1 r.1.2 = (accepts call 55 key.pub.pk r.1.1 r.1.2).via hashed := by
    simp only [via_accepts', via_call]
  rw [a, a, serve_quiet (g' := hashed) (fun z s => serve_hashed ..), bind_map_left, via_via]
  rfl

end MoulinCores.Run.Keyed
