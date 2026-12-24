import NistP.Small.Reading.OfDumpIfma384
import NistP.Small.Reading.OfImgIfma384
import NistP.Small.Reading.OfHeadAvx2384
/-! # Controls: another digit, a lost line and a lost word -/
namespace NistP.Small.Reading

def edit (l : List (List String)) (i j : ℕ) (f : String → String) := l.modify i (·.modify j f)
#control words_read : (dump Texts.ifma384 == Dumps.ifma384 && image Texts.ifma384_img == Dumps.ifma384_img && numbers Texts.avx2384_head == Text.Avx2384.heads') = true
#control words_faults : (dump (edit Texts.ifma384 4 9 (· ++ "1")) == Dumps.ifma384 || dump (Texts.ifma384.eraseIdx 900) == Dumps.ifma384 || dump (edit Texts.ifma384 900 0 fun _ => "tabel") == Dumps.ifma384 ||
  image (Texts.ifma384_img.modify 0 (·.eraseIdx 500)) == Dumps.ifma384_img || numbers (edit Texts.avx2384_head 1 109 fun _ => "23") == Text.Avx2384.heads') = false

end NistP.Small.Reading
