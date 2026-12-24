import MoulinHelped.Counted.Proof.Coordinator.FormAudit
import MoulinHelped.Counted.Proof.Coordinator.FormRun
import MoulinHelped.Counted.Proof.Coordinator.FormSum
import MoulinHelped.Counted.Proof.Coordinator.PackAnswer
open Cost MoulinMajority MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.ByteBlame (Parts)
variable {G : Setup} (k : Kit G)

theorem Makes.wider {X Y : Type} {k : Kit G} {s s' : ℕ} {r : ℕ → _root_.Cost.Rep X} {f : X → Y} {r' : ℕ → X → _root_.Cost.Rep Y} {P Q : Programs.Poly}
    (H : Makes k s r f r' P) (e : s ≤ s' := by decide) (g : P.le Q := by decide +kernel) : Makes k s' r f r' Q :=
  let ⟨c, h, l⟩ := H
  ⟨c, fun E β π _ x w u => (h E β π x w u).le (by simpa [Poly.at] using Poly.mono (β := β) (π := π) (φ := ⟨0, 0, 0, 0⟩) g), l.trans e⟩

theorem octets_made : Made (2 ^ 10) fun c => ∀ (G : Setup) E (p : ByteBlame.Parts G) w, parted p w →
    Ev E w p.octets (many (sized 1538) 129) c (2 ^ 10) := Form.octets_made
instance {E v c m} {p : ByteBlame.Parts G} [h : Ev E v p parted c m] :
    Ev E v p.octets (many (sized 1538) 129) (.comp octets_made.code c) (m + 2 ^ 10 + 1) := h.comp (octets_made.spec G E p)
theorem first_messages {β w} {l : Link G} (h : hl β l w) (n : l.n = 0) (u : Party G → Option Bytes) (j : Party G) :
    ∀ x ∈ (messages l u j)[0]?, x.1 = .nonces := Form.first_messages (Form.fit_of h) n u
theorem shaped_messages (l : Link G) (u : Party G → Option Bytes) : Shaped l (messages l u) := Form.shaped_messages u
theorem heard_makes : Makes k (2 ^ 21) (onLink (G := G) fun β t => _root_.Cost.both (words β t) (crew t)) (fun x => heard x.1 x.2.1 x.2.2)
    (fun _ x => _root_.Cost.both (found x.1.task.committee) (msgs x.1.task)) heardFee := (Form.heard_forms G).makes k
theorem shows_makes : Makes k (2 ^ 18) (onLink (G := G) words) (fun x => ByteBlame.sortMessages x.1 x.2 (Shows x.1)) (fun _ x => found x.1.task.committee)
    takenFee := (Form.shows_forms G).makes k

theorem formed_makes : Makes k (2 ^ 21) (fun β x w => onLink (G := G) (fun _ t => _root_.Cost.both (msgs t) (sized (2 ^ 21))) β x w ∧
      Shaped x.1 x.2.1 ∧ x.1.task.slots = 0) (fun x => ByteBlame.formReply x.1 x.2.1 x.2.2) (fun _ _ => view) formedFee :=
  Makes.wider ((Pack.plainly_forms G).makes k)
theorem answer_makes : Makes k (2 ^ 22) (fun β x w => onLink (G := G) (fun β t => _root_.Cost.both (past β t) (_root_.Cost.both (msgs t) (sized (2 ^ 21)))) β x w ∧
      Shaped x.1 x.2.2.1) (fun x => answer x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => view) answerFee :=
  Makes.wider ((Pack.answer_forms G).makes k)
theorem squares_makes : Makes k (2 ^ 20) (onLink (G := G) fun β t => _root_.Cost.both (past β t) (msgs t))
    (fun x => Squares x.1 x.2.1 x.2.2) (fun _ _ => sized 2) squaresFee := Makes.wider ((Pack.squares_forms G).makes k)
theorem audits_makes : Makes k (2 ^ 20) (onLink (G := G) fun β t => _root_.Cost.both (past β t) (_root_.Cost.both (common β) (_root_.Cost.both (msgs t) shown)))
    (fun x => Audits x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun _ _ => sized 2) auditsFee := Makes.wider ((Form.audits_forms G).makes k)
theorem tested_makes : Makes k (2 ^ 20)
    (onLink (G := G) fun _ t => _root_.Cost.both (sized (α := Bool) 2) (_root_.Cost.both (sized (α := Bool) 2) (_root_.Cost.both (sized (α := Prop) 2) (_root_.Cost.both (msgs t) (maybe vals)))))
    (fun x => tested' x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (fun _ x => _root_.Cost.either (found x.1.task.committee) (_root_.Cost.both vals (_root_.Cost.both (upto 32) (sparse 0 vals)))) testedFee := Makes.wider ((Form.tested_forms G).makes k)
theorem summed_makes : Makes k (2 ^ 19) (onLink (G := G) fun _ _ (s : List Twin) w => w = code s) (fun x => summed x.1 (x.2.getD · 0))
    (fun _ _ => view) summedFee := Makes.wider ((Form.shortSum_forms G).makes k)
theorem formed_off {β w} {l : Link G} (h : hl β l w) {j : Party G} (e : j ∉ seats l.task) (m : Party G → ByteBlame.Parts G) (word : Bytes)
    (given : Bool → Party G → Vals := 0) : (ByteBlame.formReply l m word given).own j = [] := Form.formed_off (Form.fit_of h) e m word given
theorem answer_off {β w} {l : Link G} (h : hl β l w) {j : Party G} (e : j ∉ seats l.task) (p : ByteBlame.RoundLog G) (m : Party G → ByteBlame.Parts G)
    (word : Bytes) : (answer l p m word).own j = [] := formed_off h e m word _

theorem word_runs : Runs k (2 ^ 21) (onLink (G := G) fun β t => _root_.Cost.both record (_root_.Cost.both (past β t) (_root_.Cost.both (common β) (msgs t))))
    (fun x => wordLow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun _ _ => sized (2 ^ 21)) wordFee :=
  let ⟨c, h, l⟩ := Form.word_runs k; ⟨c, h, l.trans (by decide)⟩
theorem taking_runs : Runs k (2 ^ 21) (fun β x w => onLink (G := G) (fun _ _ => view) β x w ∧ x.1.n < 2 ^ 299)
    (fun x => takingLow x.1 x.2) (fun β x y w => _root_.Cost.both (hlOn β x.1.task) (_root_.Cost.both (common β) any) y w ∧
      y.1.n = x.1.n + 1 ∧ y.1.party = x.1.party ∧ y.1.live = x.1.live ∧ y.1.attempts = x.1.attempts ∧ y.1.start = x.1.start)
    takingFee := Form.taking_runs k
end MoulinHelped.Counted.Cheaters
