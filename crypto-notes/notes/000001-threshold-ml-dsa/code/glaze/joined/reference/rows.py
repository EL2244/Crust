"""The numbers of the forms, beside Follow of specs/reference/glaze_joined.py."""
import os
import sys

NOTE = os.path.dirname(os.path.abspath(__file__)) + "/../../../.."
sys.path.append(NOTE + "/specs/reference")
import glaze_joined as J
from glaze_joined import le, need

PLAIN, TOSSED = 1, 4
