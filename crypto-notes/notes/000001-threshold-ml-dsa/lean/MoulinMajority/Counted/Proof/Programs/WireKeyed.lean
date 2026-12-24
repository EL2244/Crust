import MoulinMajority.Counted.Proof.Programs.WireCut
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Wire
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {x : Cut G}

instance (priority := 460) {L : List Bytes} [h : Ev E v L (strings a i) c m] : Ev E v L (sized a) c m := h.as fun _ u => u.1
instance (priority := 1100) {f : Party G → Bytes × ℕ} {i : Party G} [Source v f] [h : Ev E v f sentTo c m] [h' : Ev E v i (sized b) c' m'] :
    Ev E v (f i) wrapped (onSome (ap .get c c') (.pair (.num 1) (.num 0)) .snd) (m + m' + 2 * b + 20) := by
  have : Ev E v (([], 0) : Bytes × ℕ) wrapped (.pair (.num 1) (.num 0)) 4 := ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, rfl, by decide⟩, le_rfl⟩
  obtain ⟨u, n, h1, ⟨o, h2, e⟩, h3⟩ := (evRead h h').out
  exact e ▸ (Ev.caseOption (fun o => o.getD ([], 0)) ⟨u, n, h1, h2, h3⟩ this fun z => ev_snd z.ok).le (by omega)
theorem evCt [L : Lends E G k β π] {y : Bytes} (h : Ev E v y (sized (2 ^ 14)) c m) : Ev E v (k.K.ct y) (sized 2) (.comp (.box 13) c) (m + π + 1) :=
  h.comp fun _ u => u.1 ▸ L.ct y (u.1 ▸ u.2)
theorem evKey [L : Lends E G k β π] {y : Bytes} (h : Ev E v y (sized (2 ^ 14)) c m) : Ev E v (k.K.key y) (sized 2) (.comp (.box 12) c) (m + π + 1) :=
  h.comp fun _ u => u.1 ▸ L.key y (u.1 ▸ u.2)
def mated (β : ℕ) : _root_.Cost.Rep (Wires G) := fun s w => table (maybe (mateRep β)) (mates s.links) w ∧ ∀ l ∈ s.links, l.nonce ≠ []
instance {s : Wires G} {z} [h : Ev E v s (mated β) c m] [h' : Ev E v z (sized b) c' m'] :
    Ev E v (mates s.links z) (maybe (mateRep β)) (ap .get c c') (m + m' + 1 + 2 * b + 1) := evRead (h.as fun _ u => u.1) h'
structure Loose (t : Task G) (x : Cut G) : Prop where
  listed : ∀ j y, x.listed j = some y → j ∈ seats t ∧ y.2.length ≤ 2 ^ 18 ∧ Neat t y.1
  ps : ∀ z ∈ x.ps, z.1.2 ∈ seats t ∧ Neat t z.1.1
theorem Cuts.loose (h : Cuts l x) : Loose l.task x :=
  ⟨fun j y e => ⟨(h.listed j y e).1, (h.listed j y e).2.2.1, (h.listed j y e).2.2.2.2⟩, fun z e => ⟨(h.ps z e).1, (h.ps z e).2.2.2⟩⟩
theorem Loose.bytes {t : Task G} (h : Loose t x) (j : Party G) : (x.bytes j).length ≤ 2 ^ 18 := by
  unfold Cut.bytes; cases e : x.listed j
  exacts [by simp, (h.listed j _ e).2.1]

def paired (k : Kit G) (l : Link G) (y : Bytes) (z : (Field G × Party G) × Bytes) : W G (Party G × ℕ) :=
  need' (k.K.ct z.2) >>= fun _ => (fun n => (z.1.2, n)) <$> down (.sec (.pair (k.host l.party) z.2 (l.sent z.1.2).2
    ([l.task.part l.party, l.task.part z.1.2, y] ++ if l.task.number l.party < l.task.number z.1.2 then [(l.sent z.1.2).1, z.2] else [z.2, (l.sent z.1.2).1])
    ([l.task.part z.1.2, l.task.part l.party, y] ++ if l.task.number l.party < l.task.number z.1.2 then [(l.sent z.1.2).1, z.2] else [z.2, (l.sent z.1.2).1])))
def parted (l : Link G) (x : Cut G) (s : Wires G) : List (Party G) := (x.ps.filter fun z =>
  ¬ (mates s.links (z.1.2, x.bytes z.1.2)).elim False fun b => b.1 = l.parts ∧ (b.2.1 l.party).1 = z.2).map fun z => z.1.2
def running (l : Link G) (x : Cut G) (s : Wires G) (keys : Party G → ℕ) : W G (Link G) :=
  (l.task.partners l.party).mapM (fun j => (fun n => (j, n)) <$> down (.sec (.run (keys j) (l.sid :: (l.ends j).map fun i => l.task.part i)))) >>=
    fun runs => pure { l with keys := keys, runs := fun j => (runs.lookup j).getD 0, apart := parted l x s }
theorem keyed_eq (s : Wires G) : l.keyed k x s = (if l.task.receivers = ∅ then pure (l.parts.getD 3 []) else Hash "task" l.parts) >>= fun y =>
    x.ps.mapM (paired k l y) >>= fun got => running l x s fun j => (got.lookup j).getD (l.keys j) := by
  have : parted l x s = (x.ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ x.peerLink s j, b.parts = l.parts ∧ (b.sent l.party).1 = ct).map (·.1.2) := by
    unfold parted mates Cut.peerLink; congr 2; funext ⟨⟨_, j⟩, ct⟩; dsimp only; generalize List.find? _ s.links = o; cases o <;> simp [core]
  unfold running; rw [this]; unfold Link.keyed; dsimp only; split_ifs <;> rfl
theorem five {P : Prop} {d : Decidable P} (p q y a b : Bytes) :
    ([p, q, y] ++ if P then [a, b] else [b, a]) = [p, q, y, if P then a else b, if P then b else a] := by split_ifs <;> rfl
def Same (l l' : Link G) : Prop := ∃ a b c, l' = { l with keys := a, runs := b, apart := c }
variable (k)
theorem paired_does : Does k (2 ^ 17) (fun β => _root_.Cost.both (wl (G := G) β) (_root_.Cost.both (sized (α := Bytes) β) (_root_.Cost.both (_root_.Cost.both (field (G := G)) (cnt (α := Party G)))
    (sized (α := Bytes) (2 ^ 14))))) (fun x => paired k x.1 x.2.1 x.2.2) (fun _ _ => _root_.Cost.both cnt cnt) ⟨33 * 2 ^ 24, 16, 0, 30, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · beta_reduce; unfold paired; apply wNeed (evCt Ev.want); intro _; apply wMap
      · apply wPair
        exacts [Ev.want, Ev.want, Ev.want, by rw [five]; exact evParts (bitsWide E (by decide +kernel)),
          by rw [five]; exact evParts (bitsWide E (by decide +kernel))]
      · exact fun z => Ev.want
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem parted_makes : Makes k (2 ^ 13) (fun β => _root_.Cost.both (wl (G := G) β) (_root_.Cost.both (cutRep (G := G)) (mated (G := G) β)))
    (fun x => parted x.1 x.2.1 x.2.2) (fun _ _ => many cnt 512) ⟨49 * 2 ^ 33, 1024, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · beta_reduce; unfold parted; exact Ev.into' inferInstance
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem keyed_does : Does k (2 ^ 19) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both (cutRep (G := G)) (mated (G := G) β))) fun x =>
    ∀ z ∈ x.2.1.ps, z.2.length = 1568) (fun x => x.1.keyed k x.2.1 x.2.2) (fun β x => such (wl β) (Same x.1))
    ⟨23 * 2 ^ 35, 45 * 2 ^ 8, 0, 9 * 2 ^ 11, 0, 0, 769, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    apply wLe
    · beta_reduce; rw [keyed_eq]; apply wNext (r := sized β)
      · apply wIte Ev.wantCode
        · exact fun _ => wPure (Ev.within Ev.wantCode (by have := L.large.1; omega))
        · exact fun _ => wMono (wHashes (bitsWide E (by decide +kernel))) (fun _ _ => sized_le (bitsLow E (by decide +kernel))) fun _ _ => id
      intro y; apply wNext
      · apply wAll; · infer_instance
        intro z e
        have : Ev E (pair (pair w y.w) z.w) z.a.2 (sized (2 ^ 14)) _ _ := evShort Ev.wantCode (by rw [h.2 _ e]; decide)
        exact (paired_does k).call (x := (x.1, y.a, z.a.1, z.a.2)) Ev.want
      intro got
      obtain ⟨D, K⟩ := some_fits (inferInstance : Ev E (pair (pair w y.w) got.w) x.1.keys (table cnt) _ _)
      apply wOnce (running x.1 x.2.1 x.2.2) (r' := table cnt) ((evOver inferInstance K fun _ _ => ev_id).as fun _ u => u.1)
      intro keys _; unfold running; apply wNext
      · apply wAll; · infer_instance
        intro z _; apply wMap
        · have := evStrings (E := E) (v := pair (pair (pair (pair w y.w) got.w) keys.w) z.w) (l := (x.1.ends z.a).map fun i => x.1.task.part i) inferInstance
          apply wRun
          exacts [Ev.want, evParts (bitsBig E (by decide +kernel))]
        · exact fun n => Ev.want (r := _root_.Cost.both cnt cnt)
      intro runs; apply wPure
      have : Ev E (pair (pair (pair (pair w y.w) got.w) keys.w) runs.w) (fun j => (runs.a.lookup j).getD 0) (fits (2 ^ 20) (table cnt)) _ _ :=
        (evOver (g := fun _ => 0) inferInstance evZero fun _ _ => ev_id).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩
      have := (parted_makes k).call (E := E) (v := pair (pair (pair (pair w y.w) got.w) keys.w) runs.w) (x := x) Ev.want
      exact evSuch ⟨_, _, _, rfl⟩ (mkLink h.1.1.2)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Wire
