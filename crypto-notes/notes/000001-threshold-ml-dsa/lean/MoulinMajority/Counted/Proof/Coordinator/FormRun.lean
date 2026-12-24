import MoulinMajority.Counted.Proof.Coordinator.FormLow
import MoulinMajority.Counted.Proof.Coordinator.PackWord
import MoulinMajority.Counted.Proof.Programs.WireCommon
open Cost MoulinMajority.ByteBlame MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Wire
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Form
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame (Parts sentForm)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinMajority.Counted.Programs.Wire (wl cutRep Cuts such mated mkLink evShort evSuch)
open MoulinMajority.Counted.Programs.Safe (exLe exBind exMap exIte exPure exAs asked)
open Moulin.Proof.Box (Ora)

theorem exMatrix {δ φ} {rho : Shared.Gauss.Key} (h : Ev E v rho (sized 258) c m) : _root_.Cost.Ex E δ (wiredPort (G := G) β φ) v (oraLow (call (Ora.a rho)))
    (sized (α := Mat) (2 ^ 18)) (.comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 1) c)))) (m + 300 + φ.ora) :=
  exLe (Safe.asked (J := wiredPort β φ) (x := .ora (.a rho)) (s := 270) (f := φ.ora)
    (Safe.evPair (ev_num 0 1) (Safe.evPair (ev_num 0 1) (Safe.evPair (ev_num 1 2) h))) fun _ p => ⟨⟨_, rfl, ⟨p.1, by
      have := Small.out rho
      change Nat.size 0 + 1 + (Nat.size 1 + 1 + (code rho).size + 1) + 1 ≤ _
      simp only [Nat.size_zero, Nat.size_one, big]; omega⟩, by rw [p.1]; simp [code, Val.fst, ByteMove.isOra]⟩, p.2.trans (by omega), le_rfl⟩) (by omega)
variable (k) in
theorem word_runs : Runs k (2 ^ 20) (onLink (G := G) fun β t => _root_.Cost.both record (_root_.Cost.both (past β t) (_root_.Cost.both (common β) (msgs t))))
    (fun x => wordLow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun _ _ => sized (2 ^ 21)) wordFee := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w h => ?_, ?_⟩
  · have := has_link h
    apply exLe
    · unfold wordLow
      apply exIte Ev.wantCode
      · exact fun _ => (Safe.exFresh 64).mono (fun _ _ p => sized_le (by decide) p.1) le_rfl
      intro _; apply exIte Ev.wantCode
      · intro _
        apply exMap (exMatrix (Ev.want (e := x.2.1.rho))); intro z
        have A := (Pack.image_forms G).call (E := E) (v := pair w z.w) (evOn (x := (x.2.2.1, x.2.2.2.1, z.a)) h.1.2 inferInstance
          (ev_pair inferInstance (ev_pair inferInstance (ev_snd z.ok))))
        exact A
      · intro _
        have A := (Pack.clear_forms G).call (E := E) (v := w) (evOn (x := (x.2.2.1, x.2.2.2.2)) h.1.2 inferInstance (ev_pair inferInstance inferInstance))
        exact exPure A
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def cutOf (l : Link G) (y : ByteBlame.View G) : Cut G := (l.cut y.common (y.own l.party)).getD ⟨[], []⟩
theorem cuts_nil : Wire.Cuts l ⟨[], []⟩ := ⟨nofun, by simp [Cut.word, Cut.find], nofun, by simp⟩
theorem evNoCut : Ev E v (⟨[], []⟩ : Cut G) (such cutRep (Wire.Cuts l)) (.num 0) 1 := ⟨_, _, rfl, ⟨⟨many_nil.2 rfl, many_nil.2 rfl⟩, cuts_nil⟩, le_rfl⟩
variable (k) in
theorem cutOf_makes : Makes k (2 ^ 19 + 2 ^ 17) (onLink (G := G) fun _ _ => view) (fun x => cutOf x.1 x.2) (fun _ x => such cutRep (Wire.Cuts x.1))
    ⟨100 * 2 ^ 38, 0, 0, 2 ^ 12, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have L : Ev E w x.1 (wl β) .fst 1 := ⟨_, _, rfl, h.1.1, le_rfl⟩
    have C : Ev E w x.2.common (sized (2 ^ 28)) (.comp .fst .snd) 3 := ⟨_, _, rfl, h.2.1, le_rfl⟩
    have : Var w x.2.own (table (withDefault [] (sized (2 ^ 28)))) (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, h.2.2, le_rfl⟩⟩
    have S : Ev E w x.1.party seat _ _ := inferInstance
    have O : Ev E w (x.2.own x.1.party) (sized (2 ^ 28)) _ _ := Ev.within Ev.wantCode (by decide +kernel)
    have A := (ev_pair L (ev_pair C O)).comp (e' := x.1.cut x.2.common (x.2.own x.1.party))
      fun u p => (Wire.cut_made k).spec E β π (2 ^ 28) (x.1, x.2.common, x.2.own x.1.party) u (Nat.pow_lt_pow_right (by decide) (by decide)) p
    apply Ev.le
    · exact Ev.caseOption (fun o : Option (Cut G) => o.getD ⟨[], []⟩) A evNoCut fun z => ev_snd z.ok
    · simp only [Poly.pure]; omega
  · exact Sized.out.trans (by decide +kernel)
def stepped (l : Link G) (rid dg : Bytes) : Link G := { l with sid := rid, n := l.n + 1, digest := dg }
def closed (l : Link G) (x : Cut G) (r : Broadcast G) : Link G :=
  { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }
def finish (l : Link G) (x : Cut G) (a : Stream) (y : Bytes) : Link G × Broadcast G × Cut G :=
  (closed l x (l.common x ⟨fun _ => [], [], [], [], []⟩ a y), l.common x ⟨fun _ => [], [], [], [], []⟩ a y, x)
theorem taking_form (y : ByteBlame.View G) : takingLow l y =
    (if l.n = 0 then hashLow "rid" (l.parts ++ l.task.partyList.map (cutOf l y).bytes) else pure l.sid) >>= fun rid =>
    hashLow "view" [if l.n = 0 then rid else l.digest, y.common] >>= fun dg =>
    (fun a => finish (stepped l rid dg) (cutOf l y) a y.common) <$> if l.n + 1 = 3 then gLow "audit" [rid, (cutOf l y).word] else pure 0 := by
  unfold takingLow finish closed stepped cutOf; dsimp only; split_ifs <;> rfl
variable (k) in
theorem stepped_makes : Makes k (2 ^ 12) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both Wire.dig Wire.dig)) fun x => x.1.n < 2 ^ 299)
    (fun x => stepped x.1 x.2.1 x.2.2) (fun β _ => wl β) ⟨2 ^ 12, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have : Ev E w (x.1.n + 1) cnt _ _ := (Ev.wantCode (e := x.1.n + 1)).as fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt (by have := h.2; omega)⟩
    apply Ev.le
    · exact mkLink ⟨h.1.1.2.1, nofun, h.1.1.2.2.2⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (k) in
theorem finish_makes : Makes k (2 ^ 18 + 2 ^ 14) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both cutRep (_root_.Cost.both stream (sized β))))
      fun x => Wire.Loose x.1.task x.2.1 ∧ x.2.1.word.length ≤ 64)
    (fun x => finish x.1 x.2.1 x.2.2.1 x.2.2.2) (fun β _ => _root_.Cost.both (wl β) (_root_.Cost.both (common β) any)) ⟨12 * 2 ^ 40, 0, 0, 2 ^ 11, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have : Ev E w (⟨fun _ => [], [], [], [], []⟩ : Wires G) (mated β) (.num 0) 1 := ⟨_, _, rfl, ⟨fun _ => get_zero _, nofun⟩, le_rfl⟩
    have A := (Wire.common_makes k).call (E := E) (v := w) (x := (x.1, x.2.1, ⟨fun _ => [], [], [], [], []⟩, x.2.2)) (evSuch h.2.1 Ev.want)
    apply Ev.le
    · apply A.keep; intro u p
      beta_reduce; unfold finish closed; dsimp only at p ⊢
      generalize Link.common x.1 x.2.1 _ x.2.2.1 x.2.2.2 = r at p ⊢
      have : Has _ r u := ⟨p⟩
      have : Ev E (pair w u) x.2.1.word Wire.dig _ _ := evShort Ev.wantCode (by have := h.2.2; omega)
      have : Ev E (pair w u) r.audited picked _ _ := (inferInstance : Ev E _ r.audited audits _ _)
      exact ev_pair (mkLink h.1.1.2) (ev_pair (ev_snd p) ⟨_, _, (rfl : run E (.num 0) _ = _), trivial, le_rfl⟩)
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evText {l : List Bytes} {B j : ℕ} [h : Wire.Texts E v l B j c m] : Ev E v (encode l) (sized (B + j * (wd B + 16) + 1))
    (.comp (encodeFew_made (depth j)).code c) (m + ((3 * depth j + 3) * (B + j * (wd B + 16) + 1) +
      2 ^ depth j * (2 * (wd (B + j * (wd B + 16) + 1) * wd (B + j * (wd B + 16) + 1)) + 2 ^ 12 + depth j)) + 1) :=
  Ev.encodeFew _ h.out (le_depth j) le_rfl
variable (k) in
theorem taking_runs : Runs k (2 ^ 21) (fun β x w => onLink (G := G) (fun _ _ => view) β x w ∧ x.1.n < 2 ^ 299)
    (fun x => takingLow x.1 x.2) (fun β x y w => _root_.Cost.both (hlOn β x.1.task) (_root_.Cost.both (common β) any) y w ∧
      y.1.n = x.1.n + 1 ∧ y.1.party = x.1.party ∧ y.1.live = x.1.live ∧ y.1.attempts = x.1.attempts ∧ y.1.start = x.1.start)
    takingFee := by
  apply Exists.intro; refine ⟨fun E β π L δ φ x w h => ?_, ?_⟩
  · have A := (cutOf_makes k).call (E := E) (ev_id h.1)
    have large := h.1.1.2.2
    apply exLe
    · beta_reduce; rw [taking_form]
      apply exAs (pure (cutOf x.1 x.2) >>= fun _ => _) rfl
      apply exBind (exPure (A.as (r' := fun y u => such cutRep (Wire.Cuts x.1) y u ∧ y = cutOf x.1 x.2) fun _ p => ⟨p, rfl⟩))
      rintro ⟨y, u, ⟨p, C⟩, e⟩
      dsimp only; rw [← e]
      have : Has _ y u := ⟨p⟩
      have : Has (_root_.Cost.both (wl β) (_root_.Cost.both (sized (2 ^ 28)) any)) (x.1, x.2.common, ()) w := ⟨h.1.1.1, h.1.2.1, trivial⟩
      have : Var w x.1 (wl β) .fst 1 := ⟨fun _ => ⟨_, _, rfl, h.1.1.1, le_rfl⟩⟩
      have : Var w x.2.common (sized (2 ^ 28)) (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, h.1.2.1, le_rfl⟩⟩
      apply exBind (r := Wire.dig)
      · apply exIte Ev.wantCode
        · intro n0
          have := Wire.evStrings (evMap (g := y.bytes) (r' := Wire.dig) (inferInstance : Ev E (pair w u) x.1.task.partyList _ _ _) fun z _ =>
            evShort Ev.wantCode (by
              unfold Cut.bytes; cases q : y.listed z.a
              exacts [by simp, by have := (C.listed _ _ q).2.2.2.1 n0; simp only [Option.elim]; omega]))
          exact (exHash evText (bitsBig E (by decide +kernel))).mono (fun _ _ q => q.1) le_rfl
        · exact fun _ => exPure Ev.want
      intro rid
      apply exBind (r := Wire.dig)
      · exact (exHash Ev.wantCode ((bits₀ (a := 2 ^ 29) E (by decide +kernel)).trans (by unfold big; omega))).mono (fun _ _ q => q.1) le_rfl
      intro dg
      apply exMap (r := stream)
      · apply exIte Ev.wantCode
        · intro _
          have : Ev E (pair (pair (pair w u) rid.w) dg.w) y.word Wire.dig _ _ := evShort Ev.wantCode (by have := C.word; omega)
          exact exG Ev.want (Ev.want (r := many Wire.dig 2))
        · exact fun _ => exPure Ev.want
      intro a
      have S := (stepped_makes k).call (E := E) (v := pair (pair (pair (pair w u) rid.w) dg.w) a.w) (x := (x.1, rid.a, dg.a)) (evSuch h.2 Ev.want)
      exact ((finish_makes k).call (x := (stepped x.1 rid.a dg.a, y, a.a, x.2.common)) (evSuch ⟨C.loose, C.word⟩ (ev_pair S (ev_pair inferInstance (ev_pair inferInstance
        (Ev.within Ev.wantCode (by omega))))))).as fun _ q => ⟨⟨⟨⟨q.1, h.1.1.2⟩, rfl⟩, q.2⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Form
