import Refine.GlazeLasting.Proof.Session.Lesser
import Refine.GlazeLasting.Proof.Session.Upload
import Refine.GlazeLasting.Proof.Session.Uploaded
import Refine.GlazeLasting.Proof.Session.Projected
import Refine.GlazeLasting.Proof.Session.Early
import Refine.GlazeLasting.Proof.Session.Test
import Refine.GlazeLasting.Proof.Session.Multiply
import Refine.GlazeLasting.Proof.Session.Multiplied
import Refine.GlazeLasting.Proof.Session.Ended
/-! # The steps of a session meet their text -/
namespace Refine.GlazeLasting.Session

theorem claim : Claim := fun w _ _ => {
  upload := fun p sid dg _ _ hl hp hk => upload_law w p sid dg hl hp hk
  uploaded := fun dg _ _ i h hl on hy => uploaded_law w dg i h hl on hy
  project := fun t h => project_law w t h
  projected := fun i h hy => projected_law w i h hy
  early := fun t dg h hl on => early_law t dg h hl on
  testEarly := fun dg _ _ i h hl on hy => testEarly_law w dg i h hl on hy
  multiply := fun h hl => multiply_law w h hl
  multiplied := fun i h hy own => multiplied_law w i h hy own
  ended := ended_law }

end Refine.GlazeLasting.Session
